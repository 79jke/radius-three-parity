import RadiusThreeParity.MovingFrame

namespace RadiusThreeParity

/-- Read `distance` sites before `site`, wrapping around the ring. -/
def backCell (row : Row n) (site distance : Nat) : Bool := cell row (site + distance * n)

@[simp] theorem backCell_zero (row : Row n) (i : Nat) : backCell row i 0 = cell row i := by
  simp [backCell]

theorem backCell_next (row : Row n) (i k : Nat) : backCell row (i + 1) (k + 1) = backCell row i k := by
  unfold backCell
  rw [show i + 1 + (k + 1) * n = (i + k * n) + 1 * (n + 1) by rw [Nat.succ_mul]; omega,
    cell_add_periods]

theorem backCell_periods (row : Row n) (i k periods : Nat) :
    backCell row (i + periods * (n + 1)) k = backCell row i k := by
  unfold backCell
  rw [Nat.add_right_comm, cell_add_periods]

/-- The run ending at the indexed site has a boundary exactly `length` sites before it. -/
def HasRunLength (row : Row n) (i length : Nat) : Prop :=
  0 < length ∧ backCell row i length ≠ cell row i ∧
    ∀ k < length, backCell row i k = cell row i

theorem HasRunLength.unique {row : Row n} {i a b : Nat}
    (ha : HasRunLength row i a) (hb : HasRunLength row i b) : a = b := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact False.elim (ha.2.1 (hb.2.2 _ lt))
  · exact eq
  · exact False.elim (hb.2.1 (ha.2.2 _ gt))

theorem HasRunLength.bound {row : Row n} {i length : Nat} (h : HasRunLength row i length) :
    length ≤ n := by
  apply Nat.le_of_not_gt
  intro above
  have decomp : length % (n + 1) + length / (n + 1) * (n + 1) = length := by
    rw [Nat.mul_comm, Nat.mod_add_div]
  have same : backCell row i (length % (n + 1)) = backCell row i length := by
    unfold backCell
    conv =>
      rhs
      rw [← decomp, Nat.add_mul, ← Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm (n + 1) n,
        ← Nat.mul_assoc]
    rw [cell_add_periods]
  have lt : length % (n + 1) < length := by
    have hm : length % (n + 1) < n + 1 := Nat.mod_lt length (Nat.zero_lt_succ n)
    omega
  exact h.2.1 (same ▸ h.2.2 _ lt)

theorem backCell_covers (row : Row n) (i : Nat) (j : Fin (n + 1)) :
    ∃ k, backCell row i k = row j := by
  let k := i + n + 1 - j.val
  have width : j.val + k = i + (n + 1) := by
    have := j.isLt
    dsimp [k]
    omega
  refine ⟨k, ?_⟩
  unfold backCell
  have aligned : i + k * n + (n + 1) = j.val + k * (n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [← (seqPeriod_cell row) (i + k * n), aligned, cell_add_periods, cell_fin]

private theorem least_witness {P : Nat → Prop} (k : Nat) (w : P k) : ∃ j, P j ∧ ∀ i < j, ¬ P i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    classical
    by_cases earlier : ∃ j < k, P j
    · obtain ⟨j, hj, yes⟩ := earlier
      exact ih j hj yes
    · exact ⟨k, w, fun i hi hy => earlier ⟨i, hi, hy⟩⟩

theorem hasRunLength_of_mixed {row : Row n} (mixed : ∀ bit, row ≠ uniform n bit) (i : Nat) :
    ∃ length, HasRunLength row i length := by
  classical
  have other : ∃ j : Fin (n + 1), row j ≠ cell row i := by
    apply Classical.byContradiction
    intro no
    apply mixed (cell row i)
    funext j
    apply Classical.byContradiction
    exact fun ne => no ⟨j, ne⟩
  obtain ⟨j, diff⟩ := other
  obtain ⟨k, hk⟩ := backCell_covers row i j
  obtain ⟨length, hl, earlier⟩ := least_witness (P := fun k => backCell row i k ≠ cell row i)
    k (by simpa only [hk] using diff)
  refine ⟨length, Nat.pos_of_ne_zero ?_, hl, ?_⟩
  · intro hzero
    exact hl (hzero ▸ backCell_zero row i)
  · intro d hd
    exact Classical.byContradiction (earlier d hd)

theorem HasRunLength.shift {row : Row n} {i l : Nat} (h : HasRunLength row i l) (periods : Nat) :
    HasRunLength row (i + periods * (n + 1)) l := by
  unfold HasRunLength
  simp only [backCell_periods, cell_add_periods]
  exact h

theorem HasRunLength.grow {row : Row n} {i l : Nat} (h : HasRunLength row i l)
    (same : cell row (i + 1) = cell row i) : HasRunLength row (i + 1) (l + 1) := by
  refine ⟨by omega, by simpa only [backCell_next, same] using h.2.1, ?_⟩
  intro k hk
  cases k with
  | zero => exact backCell_zero ..
  | succ k =>
    rw [backCell_next, same]
    exact h.2.2 k (by omega)

theorem HasRunLength.reset {row : Row n} {i : Nat} (changeBit : cell row (i + 1) ≠ cell row i) :
    HasRunLength row (i + 1) 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · have h : backCell row (i + 1) 1 = cell row i := by
      simpa only [backCell_zero] using backCell_next row i 0
    rw [h]
    exact Ne.symm changeBit
  · intro k hk
    have h : k = 0 := by omega
    rw [h, backCell_zero]

/-- On a mixed row take its exact preceding run length, with zero reserved for uniform rows. -/
noncomputable def runLength (row : Row n) (i : Nat) : Nat := by
  classical
  exact if h : ∃ l, HasRunLength row i l then Classical.choose h else 0

theorem runLength_of_has {row : Row n} {i l : Nat} (h : HasRunLength row i l) : runLength row i = l := by
  classical
  simp only [runLength, dif_pos (show ∃ j, HasRunLength row i j from ⟨l, h⟩)]
  exact (Classical.choose_spec (show ∃ j, HasRunLength row i j from ⟨l, h⟩)).unique h

theorem hasRunLength_runLength {row : Row n} (mixed : ∀ bit, row ≠ uniform n bit) (i : Nat) :
    HasRunLength row i (runLength row i) := by
  obtain ⟨l, hl⟩ := hasRunLength_of_mixed mixed i
  simpa only [runLength_of_has hl] using hl

theorem runLength_uniform (bit : Bool) (i : Nat) : runLength (uniform n bit) i = 0 := by
  classical
  have no : ¬ ∃ l, HasRunLength (uniform n bit) i l := fun ⟨_, h⟩ => h.2.1 rfl
  simp [runLength, no]

theorem runLength_period (row : Row n) : SeqPeriod (runLength row) (n + 1) := by
  intro i
  classical
  by_cases existsUniform : ∃ bit, row = uniform n bit
  · obtain ⟨bit, rfl⟩ := existsUniform
    simp only [runLength_uniform]
  · have mixed : ∀ bit, row ≠ uniform n bit := fun bit eq => existsUniform ⟨bit, eq⟩
    have h := (hasRunLength_runLength mixed i).shift 1
    simpa only [Nat.one_mul] using runLength_of_has h

theorem runLength_step_same {row : Row n} {i : Nat} (h : cell row (i + 1) = cell row i) :
    runLength row (i + 1) = if runLength row i = 0 then 0 else runLength row i + 1 := by
  classical
  by_cases existsUniform : ∃ bit, row = uniform n bit
  · obtain ⟨bit, rfl⟩ := existsUniform
    simp [runLength_uniform]
  · have mixed : ∀ bit, row ≠ uniform n bit := fun bit eq => existsUniform ⟨bit, eq⟩
    have len := hasRunLength_runLength mixed i
    exact (if_neg (Nat.ne_of_gt len.1)) ▸ runLength_of_has (len.grow h)

/-- Scanner states for uniform rows, singletons, positive even runs, and longer odd runs. -/
def runClass (length : Nat) : Nat :=
  if length = 0 then 0 else if length = 1 then 1 else 2 + length % 2

theorem runClass_lt (length : Nat) : runClass length < 4 := by
  unfold runClass
  split <;> (try split) <;> omega

theorem runClass_odd (length : Nat) : runClass length % 2 = length % 2 := by
  unfold runClass
  split <;> (try split) <;> omega

noncomputable def scanner (row : Row n) (i : Nat) : Nat := runClass (runLength row i)

noncomputable def endsOddZero (row : Row n) (i : Nat) : Bool :=
  !cell row i && cell row (i + 1) && decide (runLength row i % 2 = 1)

/-- The scanner transition reads one new cell and reports a terminated odd zero run. -/
def advanceRun (state : Nat) (old new : Bool) : Option (Nat × Bool) :=
  if old = new then some (([0, 2, 3, 2] : List Nat)[state]?.getD 0, false)
  else if state = 0 then none else some (1, !old && decide (state % 2 = 1))

theorem advanceRun_scanner (row : Row n) (i : Nat) :
    advanceRun (scanner row i) (cell row i) (cell row (i + 1)) =
      some (scanner row (i + 1), endsOddZero row i) := by
  let l := runLength row i
  by_cases same : cell row (i + 1) = cell row i
  · have advance := runLength_step_same same
    have marker : endsOddZero row i = false := by
      unfold endsOddZero
      rw [same]
      cases cell row i <;> rfl
    unfold advanceRun scanner
    rw [if_pos same.symm, advance, marker]
    change some (([0, 2, 3, 2] : List Nat)[runClass l]?.getD 0, false) =
      some (runClass (if l = 0 then 0 else l + 1), false)
    by_cases h0 : l = 0
    · simp [h0, runClass]
    by_cases h1 : l = 1
    · simp [h1, runClass]
    have hs0 : l + 1 ≠ 0 := by omega
    have hs1 : l + 1 ≠ 1 := by omega
    by_cases he : l % 2 = 0
    · have ho : (l + 1) % 2 = 1 := by omega
      simp [runClass, h0, h1, hs0, hs1, he, ho]
    · have ho : l % 2 = 1 := by omega
      have he' : (l + 1) % 2 = 0 := by omega
      simp [runClass, h0, h1, hs0, hs1, ho, he']
  · have next : runLength row (i + 1) = 1 := runLength_of_has (HasRunLength.reset same)
    have mixed : ∀ bit, row ≠ uniform n bit := by
      intro bit h
      subst row
      exact same rfl
    have pos := (hasRunLength_runLength mixed i).1
    have state : scanner row i ≠ 0 := by
      unfold scanner runClass
      split <;> (try split) <;> omega
    unfold advanceRun
    rw [if_neg (Ne.symm same), if_neg state]
    unfold scanner endsOddZero
    rw [next, runClass_odd, show runClass 1 = 1 by rfl]
    cases old : cell row i <;> cases new : cell row (i + 1) <;> simp_all

end RadiusThreeParity

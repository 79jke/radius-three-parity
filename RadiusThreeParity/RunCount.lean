import RadiusThreeParity.RunLayer

namespace RadiusThreeParity

def RunCost := RunVertex → RunVertex → RunLabel → Int

def RecurrentRunTrace.restrict {graph kept : RunGraph} {n : Nat}
    (h : RecurrentRunTrace graph n) (subset : ∀ p q e, graph p q e → kept p q e) :
    RecurrentRunTrace kept n := fun row hr i => subset _ _ _ (h row hr i)

def recurrentRankCost (cost : RunCost) (rank : Row n → Int) : Prop :=
  ∀ row, sumPrefix (fun i => cost (runVertex row i) (runVertex row (i + 1)) (runLabel row i)) (n + 1) =
    rank row - rank (movingStep row)

theorem RunTrace.rank_bound {graph : RunGraph} {row : Row n} (h : RunTrace graph row)
    (cost : RunCost) (potential : RunVertex → Int) (rank : Row n → Int) (exactCost : recurrentRankCost cost rank)
    (reducedNonneg : ∀ p q e, graph p q e → 0 ≤ cost p q e + potential p - potential q) :
    rank (movingStep row) ≤ rank row := by
  have closed : potential (runVertex row (n + 1)) = potential (runVertex row 0) := by
    simpa only [Nat.zero_add] using ((runVertex_period row).comp potential) 0
  have b := closedWalk_cost_nonneg (fun i => cost (runVertex row i) (runVertex row (i + 1)) (runLabel row i))
    (fun i => potential (runVertex row i)) (n + 1) closed (fun i _ => reducedNonneg _ _ _ (h i))
  rw [exactCost] at b
  omega

theorem RunTrace.rank_keep {graph : RunGraph} {row : Row n} (h : RunTrace graph row)
    (cost : RunCost) (potential : RunVertex → Int) (rank : Row n → Int) (exactCost : recurrentRankCost cost rank)
    (reducedNonneg : ∀ p q e, graph p q e → 0 ≤ cost p q e + potential p - potential q)
    (equal : rank (movingStep row) = rank row) :
    RunTrace (fun p q e => graph p q e ∧ cost p q e + potential p - potential q = 0) row := by
  have closed : potential (runVertex row (n + 1)) = potential (runVertex row 0) := by
    simpa only [Nat.zero_add] using ((runVertex_period row).comp potential) 0
  have total : sumPrefix (fun i => cost (runVertex row i) (runVertex row (i + 1)) (runLabel row i)) (n + 1) = 0 := by
    rw [exactCost, equal, Int.sub_self]
  intro i
  refine ⟨h i, ?_⟩
  have atMod := closedWalk_reduced_zero
    (fun j => cost (runVertex row j) (runVertex row (j + 1)) (runLabel row j))
    (fun i => potential (runVertex row i)) (n + 1) closed (fun j _ => reducedNonneg _ _ _ (h j))
    total (i % (n + 1)) (Nat.mod_lt _ (Nat.zero_lt_succ n))
  dsimp only at atMod
  rwa [(runVertex_period row).mod, (runVertex_period row).succ_mod, (runLabel_period row).mod] at atMod

theorem RecurrentRunTrace.rank {graph kept : RunGraph} {n : Nat} (h : RecurrentRunTrace graph n)
    (cost : RunCost) (potential : RunVertex → Int) (rank : Row n → Int) (exactCost : recurrentRankCost cost rank)
    (certificate : ∀ p q e, graph p q e → 0 ≤ cost p q e + potential p - potential q ∧
      (cost p q e + potential p - potential q = 0 → kept p q e)) :
    RecurrentRunTrace kept n ∧ ∀ row, Recurrent movingStep row → rank (movingStep row) = rank row := by
  have nonneg p q e (he : graph p q e) := (certificate p q e he).1
  have equal : ∀ row, Recurrent movingStep row → rank (movingStep row) = rank row :=
    fun _ hr => rank_eq_of_recurrent movingStep rank
      (fun row hrec => (h row hrec).rank_bound cost potential rank exactCost nonneg) hr
  refine ⟨?_, equal⟩
  intro row hr i
  obtain ⟨edge, zero⟩ := (h row hr).rank_keep cost potential rank exactCost nonneg (equal row hr) i
  exact (certificate _ _ _ edge).2 zero

def runMarkerCost : RunCost := fun _ _ e => Int.ofNat e.xMarker.toNat - Int.ofNat e.yMarker.toNat

theorem runMarkerCost_exact (n : Nat) : recurrentRankCost runMarkerCost (countMarkers (n := n)) := by
  intro row
  exact sumPrefix_sub _ _ _

theorem marker_false_of_count_zero {row : Row n} (zero : countMarkers row = 0) (i : Nat) :
    (runLabel row i).xMarker = false := by
  have h := zero_of_sumPrefix_eq_zero _ _ (fun j _ => Int.ofNat_nonneg (runLabel row j).xMarker.toNat)
    zero (i % (n + 1)) (Nat.mod_lt i (Nat.zero_lt_succ n))
  rw [(runLabel_period row).mod] at h
  cases hx : (runLabel row i).xMarker <;> simp_all

/-- Count zero cells at the sites read by the run graph. -/
def countZeros (row : Row n) : Int :=
  sumPrefix (fun i => 1 - Int.ofNat (cell row (i + 20)).toNat) (n + 1)

def runZeroCost : RunCost := fun _ _ e =>
  Int.ofNat (localRule (e.word % 128)).toNat - Int.ofNat (e.word % 2)

theorem runZeroCost_exact (n : Nat) : recurrentRankCost runZeroCost (countZeros (n := n)) := by
  intro row
  have equate i : runZeroCost (runVertex row i) (runVertex row (i + 1)) (runLabel row i) =
        (1 - Int.ofNat (cell row (i + 20)).toNat) -
          (1 - Int.ofNat (cell (movingStep row) (i + 20)).toNat) := by
    unfold runZeroCost runLabel
    dsimp only
    have last : readWord (cell row) i 21 % 2 = (cell row (i + 20)).toNat := readWord_last _ _ _
    have move : localRule (readWord (cell row) i 21 % 128) = cell (movingStep row) (i + 20) := by
      have slice : readWord (cell row) i 21 % 128 = readWord (cell row) (i + 14) 7 :=
        readWord_shift_to_end _ _ 14 7
      rw [slice, ← movingStep_fromLeft]
    rw [last, move]
    omega
  rw [sumPrefix_congr (fun i _ => equate i), sumPrefix_sub]
  rfl

theorem rank_eq_of_recurrent_subset (f : α → α) (rank : α → Int) (onOrbit : α → Prop)
    (preserved : ∀ a, Recurrent f a → onOrbit a → onOrbit (f a))
    (noninc : ∀ a, Recurrent f a → onOrbit a → rank (f a) ≤ rank a) {a : α}
    (recurs : Recurrent f a) (ha : onOrbit a) : rank (f a) = rank a := by
  have invariant {b : α} (hb : Recurrent f b) (inside : onOrbit b) (t : Nat) : onOrbit (evolve f b t) := by
    induction t with
    | zero => exact inside
    | succ t ih => exact preserved _ (recurrent_evolve hb t) ih
  have decrease {b : α} (hb : Recurrent f b) (inside : onOrbit b) (t : Nat) : rank (evolve f b t) ≤ rank b := by
    induction t with
    | zero => exact Int.le_refl _
    | succ t ih => exact Int.le_trans (noninc _ (recurrent_evolve hb t) (invariant hb inside t)) ih
  obtain ⟨t, positive, returns⟩ := show ∃ t, 0 < t ∧ evolve f a t = a from recurs
  have h := decrease (recurrent_step recurs) (preserved a recurs ha) (t - 1)
  change rank (evolve f (evolve f a 1) (t - 1)) ≤ rank (f a) at h
  rw [← evolve_add, show 1 + (t - 1) = t by omega, returns] at h
  exact Int.le_antisymm (noninc a recurs ha) h

/-- If all length-21 words are uniform, adjacent sites agree around the ring. -/
theorem uniform_of_runWindows {row : Row n}
    (h : ∀ i, (runLabel row i).word = 0 ∨ (runLabel row i).word = 2 ^ 21 - 1) :
    ∃ bit, row = uniform n bit := by
  have adjacent i : cell row (i + 1) = cell row i := by
    let j := i + 19 * n
    have hs : readWord (cell row) j 21 % 4 = readWord (cell row) (j + 19) 2 :=
      readWord_shift_to_end _ _ 19 2
    have pair := h j
    change readWord (cell row) j 21 = 0 ∨ readWord (cell row) j 21 = 2 ^ 21 - 1 at pair
    have start : j + 19 = i + 19 * (n + 1) := by dsimp [j]; omega
    have shift : readWord (cell row) (j + 19) 2 = readWord (cell row) i 2 := by
      rw [start]
      exact (seqPeriod_readWord (seqPeriod_cell row) 2).add_mul i 19
    have bits : readWord (cell row) i 2 = 2 * (cell row i).toNat + (cell row (i + 1)).toNat := by
      simp only [readWord, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    rw [shift, bits] at hs
    rcases pair with z | full
    · rw [z] at hs
      cases hl : cell row i <;> cases hr : cell row (i + 1) <;> simp_all
    · rw [full] at hs
      cases hl : cell row i <;> cases hr : cell row (i + 1) <;> simp_all
  refine ⟨cell row 0, row_ext_cell fun i => ?_⟩
  change cell row i = cell row 0
  induction i with
  | zero => rfl
  | succ i ih => exact (adjacent i).trans ih

/-- The zero-marker case is certified by the zero-cell rank. -/
theorem uniform_of_zeroMarkerCount {graph allowed kept : RunGraph} {row : Row n}
    (trace : RecurrentRunTrace graph n) (hr : Recurrent movingStep row)
    (constant : ∀ row : Row n, Recurrent movingStep row → countMarkers (movingStep row) = countMarkers row)
    (zero : countMarkers row = 0) (odd : (n + 1) % 2 = 1)
    (prune : OddPruning (fun p q e => graph p q e ∧ e.xMarker = false ∧ e.yMarker = false) allowed)
    (potential : RunVertex → Int)
    (certificate : ∀ p q e, allowed p q e → 0 ≤ runZeroCost p q e + potential p - potential q)
    (pruneEqual : OddPruning (fun p q e => allowed p q e ∧ runZeroCost p q e + potential p - potential q = 0) kept)
    (onlyUniform : ∀ p q e, kept p q e → e.word = 0 ∨ e.word = 2 ^ 21 - 1) :
    ∃ bit, row = uniform n bit := by
  have allowedTrace (r : Row n) (rec : Recurrent movingStep r) (empty : countMarkers r = 0) :
      RunTrace allowed r := by
    have base : RunTrace (fun p q e => graph p q e ∧ e.xMarker = false ∧ e.yMarker = false) r := by
      intro i
      have nextEmpty := (constant r rec).trans empty
      exact ⟨trace r rec i, marker_false_of_count_zero empty i, marker_false_of_count_zero nextEmpty i⟩
    exact base.prune odd prune
  have equal := rank_eq_of_recurrent_subset movingStep countZeros (fun r => countMarkers r = 0)
    (fun r rec empty => (constant r rec).trans empty)
    (fun r rec empty => (allowedTrace r rec empty).rank_bound runZeroCost potential countZeros
      (runZeroCost_exact n) certificate) hr zero
  have equalTrace := (allowedTrace row hr zero).rank_keep runZeroCost potential countZeros
    (runZeroCost_exact n) certificate equal
  exact uniform_of_runWindows (fun i => onlyUniform _ _ _ (equalTrace.prune odd pruneEqual i))

end RadiusThreeParity

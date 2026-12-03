import RadiusThreeParity.Words

namespace RadiusThreeParity

/-- A window constraint at every position on each recurrent row of this odd ring. -/
def WindowInvariant (n width : Nat) (allow : Nat → Prop) : Prop :=
  ∀ row : Row n, Recurrent step row → ∀ i, allow (readWord (cell row) i width)

def WordEdge (width : Nat) (allow : Nat → Prop) (p q word : Nat) : Prop :=
  allow word ∧ word < 2 ^ (width + 1) ∧ p = word / 2 ∧ q = word % 2 ^ width

theorem WindowInvariant.prune {n k : Nat} {allow kept : Nat → Prop}
    (h : WindowInvariant n (k + 1) allow) (odd : (n + 1) % 2 = 1)
    (cert : OddPruning (WordEdge k allow) (WordEdge k kept)) :
    WindowInvariant n (k + 1) kept := by
  intro row periodic i
  let label j := readWord (cell row) j (k + 1)
  let vertex j := readWord (cell row) j k
  have trace : Along (WordEdge k allow) vertex label (n + 1) := by
    intro j _
    exact ⟨h row periodic j, readWord_lt .., (readWord_source (cell row) j k).symm,
      (readWord_target (cell row) j k).symm⟩
  have closed : vertex (n + 1) = vertex 0 := by
    simpa only [Nat.zero_add] using seqPeriod_readWord (seqPeriod_cell row) k 0
  have hj := Nat.mod_lt i (Nat.zero_lt_succ n)
  have accepted := (cert.sound trace closed odd (i % (n + 1)) hj).1
  simpa only [label, (seqPeriod_readWord (seqPeriod_cell row) (k + 1)).mod i] using accepted

/-- Witnesses for removing edges of a de Bruijn graph on odd rings. -/
def wordPruning (k : Nat) (allow kept : Nat → Prop) (level : Nat → Nat)
    (color : Nat → Bool) (active : Nat → Prop)
    (checks : ∀ w < 2 ^ (k + 1), allow w →
      let p := w / 2
      let q := w % 2 ^ k
      level p ≤ level q ∧ (level p = level q →
        (¬ active (level p) → color q = !color p) ∧ (active (level p) → kept w))) :
    OddPruning (WordEdge k allow) (WordEdge k kept) where
  level := level
  color := color
  active := active
  ordered := by
    intro p q w edge
    obtain ⟨hw, bound, hp, hq⟩ := edge
    simpa only [hp, hq] using (checks w bound hw).1
  alternate := by
    intro p q w edge same inactive
    obtain ⟨hw, bound, hp, hq⟩ := edge
    rw [hp, hq] at same ⊢
    rw [hp] at inactive
    exact ((checks w bound hw).2 same).1 inactive
  retain := by
    intro p q w edge same isActive
    obtain ⟨hw, bound, hp, hq⟩ := edge
    rw [hp, hq] at same
    rw [hp] at isActive
    exact ⟨((checks w bound hw).2 same).2 isActive, bound, hp, hq⟩

def WindowRank (width : Nat) (weight : Nat → Int) (row : Row n) : Int :=
  sumPrefix (fun i => weight (readWord (cell row) (i + 3) width)) (n + 1)

def windowReduced (m : Nat) (weight potential : Nat → Int) (word : Nat) : Int :=
  weight (word / 8 % 2 ^ m) - weight (outputWord word m) +
    potential (word / 2) - potential (word % 2 ^ (m + 5))

private def rankCost (m : Nat) (weight : Nat → Int) (row : Row n) (i : Nat) : Int :=
  weight (readWord (cell row) (i + 3) m) - weight (readWord (cell (step row)) (i + 3) m)

private theorem sum_rankCost (m : Nat) (weight : Nat → Int) (row : Row n) :
    sumPrefix (rankCost m weight row) (n + 1) =
      WindowRank m weight row - WindowRank m weight (step row) :=
  sumPrefix_sub _ _ _

private theorem windowReduced_trace (m : Nat) (weight potential : Nat → Int) (row : Row n) (i : Nat) :
    windowReduced m weight potential (readWord (cell row) i (m + 6)) =
      rankCost m weight row i + potential (readWord (cell row) i (m + 5)) -
        potential (readWord (cell row) (i + 1) (m + 5)) := by
  unfold windowReduced rankCost
  rw [readWord_center, outputWord_readWord, readWord_source (cell row) i (m + 5),
    readWord_target (cell row) i (m + 5)]

/-- Eliminate every edge of strictly positive reduced cost on a periodic orbit. -/
theorem WindowInvariant.rank {n m : Nat} {allow : Nat → Prop}
    (h : WindowInvariant n (m + 6) allow) (weight potential : Nat → Int)
    (certificate : ∀ word < 2 ^ (m + 6), allow word → 0 ≤ windowReduced m weight potential word) :
    WindowInvariant n (m + 6) (fun word => allow word ∧ windowReduced m weight potential word = 0) := by
  let trace (row : Row n) (i : Nat) := potential (readWord (cell row) i (m + 5))
  have hp (row : Row n) : SeqPeriod (trace row) (n + 1) :=
    (seqPeriod_readWord (seqPeriod_cell row) _).comp potential
  have closed (row : Row n) : trace row (n + 1) = trace row 0 := by
    simpa only [Nat.zero_add] using hp row 0
  have nonneg (row : Row n) (hr : Recurrent step row) (i : Nat) :
      0 ≤ rankCost m weight row i + trace row i - trace row (i + 1) := by
    rw [← windowReduced_trace m weight potential row i]
    exact certificate _ (readWord_lt ..) (h row hr i)
  have noninc (row : Row n) (hr : Recurrent step row) :
      WindowRank m weight (step row) ≤ WindowRank m weight row := by
    have total := closedWalk_cost_nonneg (rankCost m weight row) (trace row) (n + 1)
      (closed row) (fun i _ => nonneg row hr i)
    rw [sum_rankCost] at total
    omega
  intro row hr i
  refine ⟨h row hr i, ?_⟩
  have equal := rank_eq_of_recurrent step (WindowRank m weight) noninc hr
  have total : sumPrefix (rankCost m weight row) (n + 1) = 0 := by rw [sum_rankCost, equal]; simp
  have edgeZero := closedWalk_reduced_zero (rankCost m weight row) (trace row) (n + 1)
    (closed row) (fun j _ => nonneg row hr j) total (i % (n + 1)) (Nat.mod_lt _ (Nat.zero_lt_succ n))
  rw [← windowReduced_trace m weight potential row] at edgeZero
  simpa only [(seqPeriod_readWord (seqPeriod_cell row) (m + 6)).mod i] using edgeZero

def WordLift (before after : Nat) (allow : Nat → Prop) (word : Nat) : Prop :=
  ∀ shift ≤ after - before, allow (word / 2 ^ shift % 2 ^ before)

theorem WindowInvariant.lift {n m k : Nat} {allow : Nat → Prop}
    (h : WindowInvariant n m allow) (bound : m ≤ k) :
    WindowInvariant n k (WordLift m k allow) := by
  intro row hr i r hr'
  let l := k - m - r
  have width : l + m + r = k := by omega
  have slice := readWord_slice (cell row) i l m r
  rw [width] at slice
  exact (slice.symm ▸ h row hr (i + l))

def WordPair (m : Nat) (allow : Nat → Prop) (word : Nat) : Prop :=
  WordLift m (m + 6) allow word ∧ allow (outputWord word m)

theorem WindowInvariant.pair {n m : Nat} {allow : Nat → Prop} (h : WindowInvariant n m allow) :
    WindowInvariant n (m + 6) (WordPair m allow) := by
  intro row hr i
  refine ⟨h.lift (by omega) row hr i, ?_⟩
  rw [outputWord_readWord]
  exact h (step row) (recurrent_step hr) (i + 3)

/-- Retain width-`m` words supported as both input suffixes and output words of a pair. -/
theorem WindowInvariant.projectPair {n m : Nat} {pair allowed : Nat → Prop}
    (h : WindowInvariant n (m + 6) pair)
    (cert : ∀ w, (∃ input < 2 ^ (m + 6), pair input ∧ input % 2 ^ m = w) →
      (∃ input < 2 ^ (m + 6), pair input ∧ outputWord input m = w) → allowed w) :
    WindowInvariant n m allowed := by
  intro row hr i
  apply cert
  · let j := i + 6 * n
    refine ⟨readWord (cell row) j (m + 6), readWord_lt .., h row hr j, ?_⟩
    have width : m + 6 = 6 + m := by omega
    rw [width, readWord_shift_to_end]
    change readWord (cell row) (i + 6 * n + 6) m = _
    rw [show i + 6 * n + 6 = i + 6 * (n + 1) by omega]
    exact (seqPeriod_readWord (seqPeriod_cell row) m).add_mul i 6
  · obtain ⟨prev, hprev, stepPrev⟩ := recurrent_predecessor hr
    let j := i + 3 * n
    refine ⟨readWord (cell prev) j (m + 6), readWord_lt .., h prev hprev j, ?_⟩
    rw [outputWord_readWord, stepPrev]
    change readWord (cell row) (i + 3 * n + 3) m = _
    rw [show i + 3 * n + 3 = i + 3 * (n + 1) by omega]
    exact (seqPeriod_readWord (seqPeriod_cell row) m).add_mul i 3

end RadiusThreeParity

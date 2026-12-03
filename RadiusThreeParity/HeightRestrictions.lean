import RadiusThreeParity.HeightLayer

namespace RadiusThreeParity

theorem MovingOrbit.heightVertex_twist (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1)
    (mode : HeightMode) (maximum : Int) (valid : mode.validRange (2 * maximum - orb.center 0))
    (center : ∀ t, orb.center t = orb.center 0) (upper : ∀ t i, orb.height t i ≤ maximum)
    (t i : Nat) : orb.heightVertex mode maximum t (i + (n + 1)) =
      (orb.heightVertex mode maximum t i).reflect mode.classes := by
  unfold MovingOrbit.heightVertex
  rw [runVertex_period (orb.row t) i, phaseBit_shift i (n + 1) odd,
    orb.deficit_reflect odd center maximum t i, orb.deficit_reflect odd center maximum (t + 1) i]
  unfold makeHeightVertex
  rw [mode.classOf_reflect valid (orb.deficit_bounds odd center maximum upper t i),
    mode.classOf_reflect valid (orb.deficit_bounds odd center maximum upper (t + 1) i)]
  rfl

theorem phaseBit_double (i period : Nat) : phaseBit (i + 2 * period) = phaseBit i := by
  unfold phaseBit
  rw [show (i + 2 * period) % 2 = i % 2 by omega]

theorem MovingOrbit.heightVertex_spacePeriod (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1)
    (mode : HeightMode) (maximum : Int) (t : Nat) :
    SeqPeriod (orb.heightVertex mode maximum t) (2 * (n + 1)) := by
  intro i
  unfold MovingOrbit.heightVertex
  rw [(runVertex_period (orb.row t)).add_mul i 2, phaseBit_double,
    orb.deficit_period odd maximum t i, orb.deficit_period odd maximum (t + 1) i]

theorem MovingOrbit.heightLabel_spacePeriod (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1)
    (mode : HeightMode) (maximum : Int) (t : Nat) :
    SeqPeriod (orb.heightLabel mode maximum t) (2 * (n + 1)) := by
  intro i
  unfold MovingOrbit.heightLabel
  rw [(runLabel_period (orb.row t)).add_mul i 2, orb.deficit_period odd maximum t i,
    orb.deficit_period odd maximum (t + 1) i, Nat.add_right_comm i (2 * (n + 1)) 1,
    orb.deficit_period odd maximum t (i + 1), orb.deficit_period odd maximum (t + 1) (i + 1)]

theorem MovingOrbit.heightVertex_timePeriod (orb : MovingOrbit n) (mode : HeightMode)
    (maximum : Int) (i : Nat) : SeqPeriod (fun t => orb.heightVertex mode maximum t i) orb.period := by
  intro t
  change orb.heightVertex mode maximum (t + orb.period) i = orb.heightVertex mode maximum t i
  unfold MovingOrbit.heightVertex MovingOrbit.deficit MovingOrbit.height
  rw [orb.timePeriod t, Nat.add_right_comm t orb.period 1, orb.timePeriod (t + 1)]

theorem MovingOrbit.heightLabel_timePeriod (orb : MovingOrbit n) (mode : HeightMode)
    (maximum : Int) (i : Nat) : SeqPeriod (fun t => orb.heightLabel mode maximum t i) orb.period := by
  intro t
  change orb.heightLabel mode maximum (t + orb.period) i = orb.heightLabel mode maximum t i
  unfold MovingOrbit.heightLabel MovingOrbit.deficit MovingOrbit.height
  rw [orb.timePeriod t, Nat.add_right_comm t orb.period 1, orb.timePeriod (t + 1)]

theorem HeightTrace.prune {graph kept : HeightGraph} {orb : MovingOrbit n} {mode : HeightMode} {maximum : Int}
    (h : HeightTrace graph orb mode maximum) (odd : (n + 1) % 2 = 1)
    (valid : mode.validRange (2 * maximum - orb.center 0))
    (center : ∀ t, orb.center t = orb.center 0) (upper : ∀ t i, orb.height t i ≤ maximum)
    (cert : TwistedPruning (HeightVertex.reflect mode.classes) graph kept) : HeightTrace kept orb mode maximum := by
  intro t i
  have phase := orb.heightVertex_twist odd mode maximum valid center upper t 0
  have starts := orb.heightVertex_spacePeriod odd mode maximum t 0
  simp only [Nat.zero_add] at phase starts
  have result := cert.sound (fun j _ => h t j) phase starts (Nat.zero_lt_succ n)
    (i % (2 * (n + 1))) (Nat.mod_lt _ (by omega))
  rwa [(orb.heightVertex_spacePeriod odd mode maximum t).mod,
    (orb.heightVertex_spacePeriod odd mode maximum t).succ_mod,
    (orb.heightLabel_spacePeriod odd mode maximum t).mod] at result

def HeightPairGraph (graph : HeightGraph) : (HeightVertex × HeightVertex) →
    (HeightVertex × HeightVertex) → (HeightLabel × HeightLabel) → Prop := fun p q e =>
  graph p.1 q.1 e.1 ∧ graph p.2 q.2 e.2 ∧
    outputWord p.1.window 14 = p.2.window % 2 ^ 14 ∧ p.1.y = p.2.x ∧
    localRule (e.1.word % 128) = (e.2.word % 2 == 1)

def pairedTwist (classes : Nat) (vertex : HeightVertex × HeightVertex) : HeightVertex × HeightVertex :=
  (vertex.1.reflect classes, vertex.2.reflect classes)

private theorem height_trace_pair {graph : HeightGraph} {orb : MovingOrbit n} {mode : HeightMode} {maximum : Int}
    (h : HeightTrace graph orb mode maximum) (t i : Nat) : HeightPairGraph graph
      (orb.heightVertex mode maximum t i, orb.heightVertex mode maximum (t + 1) i)
      (orb.heightVertex mode maximum t (i + 1), orb.heightVertex mode maximum (t + 1) (i + 1))
      (orb.heightLabel mode maximum t i, orb.heightLabel mode maximum (t + 1) i) := by
  refine ⟨h t i, h (t + 1) i, ?_, rfl, ?_⟩
  · change outputWord (readWord (cell (orb.row t)) i 20) 14 =
      readWord (cell (orb.row (t + 1))) i 20 % 2 ^ 14
    rw [outputWord_movingStep, orb.next]
    exact (readWord_shift_to_end _ _ 6 14).symm
  · change localRule (readWord (cell (orb.row t)) i 21 % 128) =
      (readWord (cell (orb.row (t + 1))) i 21 % 2 == 1)
    have hleft : readWord (cell (orb.row t)) i 21 % 128 = readWord (cell (orb.row t)) (i + 14) 7 :=
      readWord_shift_to_end _ _ 14 7
    rw [hleft, ← movingStep_fromLeft, readWord_last, orb.next]
    cases cell (movingStep (orb.row t)) (i + 20) <;> rfl

/-- Use consecutive row pairs to remove edges without temporal support. -/
theorem HeightTrace.closePairs {graph kept : HeightGraph} {orb : MovingOrbit n} {mode : HeightMode} {maximum : Int}
    (h : HeightTrace graph orb mode maximum) (odd : (n + 1) % 2 = 1)
    (valid : mode.validRange (2 * maximum - orb.center 0))
    (center : ∀ t, orb.center t = orb.center 0) (upper : ∀ t i, orb.height t i ≤ maximum)
    (paired : (HeightVertex × HeightVertex) → (HeightVertex × HeightVertex) → (HeightLabel × HeightLabel) → Prop)
    (cert : TwistedPruning (pairedTwist mode.classes) (HeightPairGraph graph) paired)
    (project : ∀ p q e,
      (∃ r s f, paired (p, r) (q, s) (e, f)) →
      (∃ r s f, paired (r, p) (s, q) (f, e)) → kept p q e) : HeightTrace kept orb mode maximum := by
  let a t i := orb.heightVertex mode maximum t i
  let b t i := orb.heightLabel mode maximum t i
  have allPairs (t i : Nat) : paired (a t i, a (t + 1) i) (a t (i + 1), a (t + 1) (i + 1))
      (b t i, b (t + 1) i) := by
    have first : (a t (n + 1), a (t + 1) (n + 1)) = pairedTwist mode.classes (a t 0, a (t + 1) 0) := by
      have h1 := orb.heightVertex_twist odd mode maximum valid center upper t 0
      have h2 := orb.heightVertex_twist odd mode maximum valid center upper (t + 1) 0
      simp only [Nat.zero_add] at h1 h2
      exact Prod.ext h1 h2
    have closed : (a t (2 * (n + 1)), a (t + 1) (2 * (n + 1))) = (a t 0, a (t + 1) 0) := by
      have p1 := orb.heightVertex_spacePeriod odd mode maximum t 0
      have p2 := orb.heightVertex_spacePeriod odd mode maximum (t + 1) 0
      simp only [Nat.zero_add] at p1 p2
      simp only [a, p1, p2]
    have hp := cert.sound (fun j _ => height_trace_pair h t j) first closed (Nat.zero_lt_succ n)
      (i % (2 * (n + 1))) (Nat.mod_lt _ (by omega))
    dsimp only [a, b] at hp ⊢
    rwa [(orb.heightVertex_spacePeriod odd mode maximum t).mod,
      (orb.heightVertex_spacePeriod odd mode maximum t).succ_mod,
      (orb.heightVertex_spacePeriod odd mode maximum (t + 1)).mod,
      (orb.heightVertex_spacePeriod odd mode maximum (t + 1)).succ_mod,
      (orb.heightLabel_spacePeriod odd mode maximum t).mod,
      (orb.heightLabel_spacePeriod odd mode maximum (t + 1)).mod] at hp
  intro t i
  apply project
  · exact ⟨_, _, _, allPairs t i⟩
  · let prev := t + orb.period - 1
    have hp : prev + 1 = t + orb.period := by have := orb.positive; dsimp [prev]; omega
    have prevEdge := allPairs prev i
    rw [hp] at prevEdge
    have aPeriod j : a (t + orb.period) j = a t j := orb.heightVertex_timePeriod mode maximum j t
    have bPeriod j : b (t + orb.period) j = b t j := orb.heightLabel_timePeriod mode maximum j t
    rw [aPeriod, aPeriod, bPeriod] at prevEdge
    exact ⟨_, _, _, prevEdge⟩

abbrev HeightWeight := Nat → HeightState → Nat → Int

def heightEdgeCost (m : Nat) (weight : HeightWeight) (vertex : HeightVertex) (label : HeightLabel) : Int :=
  weight (label.word % 2 ^ m) vertex.x label.xMarker -
    weight (outputWord label.word 15 % 2 ^ m) vertex.y label.yMarker

private noncomputable def movingHeightRank (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    (m : Nat) (weight : HeightWeight) (t : Nat) : Int :=
  sumPrefix (fun i => weight ((orb.heightLabel mode maximum t i).word % 2 ^ m)
    (orb.heightVertex mode maximum t i).x (orb.heightLabel mode maximum t i).xMarker) (2 * (n + 1))

private theorem heightRank_exact (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    {m : Nat} (width : m ≤ 15) (weight : HeightWeight) (t : Nat) :
    sumPrefix (fun i => heightEdgeCost m weight (orb.heightVertex mode maximum t i)
      (orb.heightLabel mode maximum t i)) (2 * (n + 1)) =
      movingHeightRank orb mode maximum m weight t - movingHeightRank orb mode maximum m weight (t + 1) := by
  have aligned i : outputWord (readWord (cell (orb.row t)) i 21) 15 % 2 ^ m =
      readWord (cell (orb.row (t + 1))) i 21 % 2 ^ m := by
    rw [outputWord_movingStep, orb.next]
    have w1 : 15 - m + m = 15 := by omega
    have w2 : 21 - m + m = 21 := by omega
    have s1 := readWord_shift_to_end (cell (movingStep (orb.row t))) (i + 6) (15 - m) m
    have s2 := readWord_shift_to_end (cell (movingStep (orb.row t))) i (21 - m) m
    rw [w1] at s1
    rw [w2] at s2
    rw [s1, s2, show i + 6 + (15 - m) = i + (21 - m) by omega]
  unfold movingHeightRank
  rw [← sumPrefix_sub]
  apply sumPrefix_congr
  intro i _
  have h : outputWord (orb.heightLabel mode maximum t i).word 15 % 2 ^ m =
      (orb.heightLabel mode maximum (t + 1) i).word % 2 ^ m := aligned i
  simp only [heightEdgeCost, h]
  rfl

theorem HeightTrace.rank {graph kept : HeightGraph} {orb : MovingOrbit n} {mode : HeightMode} {maximum : Int}
    (h : HeightTrace graph orb mode maximum) (odd : (n + 1) % 2 = 1)
    (m : Nat) (width : m ≤ 15) (weight : HeightWeight) (potential : HeightVertex → Int)
    (certificate : ∀ p q e, graph p q e → 0 ≤ heightEdgeCost m weight p e + potential p - potential q ∧
      (heightEdgeCost m weight p e + potential p - potential q = 0 → kept p q e)) :
    HeightTrace kept orb mode maximum := by
  let vertex t i := orb.heightVertex mode maximum t i
  let label t i := orb.heightLabel mode maximum t i
  let cost t i := heightEdgeCost m weight (vertex t i) (label t i)
  let rank := movingHeightRank orb mode maximum m weight
  let count := 2 * (n + 1)
  have closed t : potential (vertex t count) = potential (vertex t 0) := by
    simpa only [Nat.zero_add] using ((orb.heightVertex_spacePeriod odd mode maximum t).comp potential) 0
  have nonneg t i : 0 ≤ cost t i + potential (vertex t i) - potential (vertex t (i + 1)) :=
    (certificate _ _ _ (h t i)).1
  have exact t : sumPrefix (cost t) count = rank t - rank (t + 1) := heightRank_exact orb mode maximum width weight t
  have noninc t : rank (t + 1) ≤ rank t := by
    have b := closedWalk_cost_nonneg (cost t) (fun i => potential (vertex t i)) count (closed t) (fun i _ => nonneg t i)
    rw [exact t] at b
    omega
  have rankPeriod t : rank (t + orb.period) = rank t := by
    unfold rank movingHeightRank
    apply sumPrefix_congr
    intro i _
    have he := orb.heightLabel_timePeriod mode maximum i t
    have hp := orb.heightVertex_timePeriod mode maximum i t
    dsimp only at he hp
    rw [he, hp]
  have allLE t k : rank (t + k) ≤ rank t := by
    induction k with
    | zero => exact Int.le_refl _
    | succ k ih => exact Int.le_trans (noninc (t + k)) ih
  intro t i
  have backwards := allLE (t + 1) (orb.period - 1)
  have aligned : t + 1 + (orb.period - 1) = t + orb.period := by have := orb.positive; omega
  rw [aligned, rankPeriod] at backwards
  have eqRank := Int.le_antisymm backwards (noninc t)
  have total : sumPrefix (cost t) count = 0 := by rw [exact t, eqRank, Int.sub_self]
  have index : i % count < count := Nat.mod_lt _ (by dsimp [count]; omega)
  have zero := closedWalk_reduced_zero (cost t) (fun i => potential (vertex t i)) count (closed t)
    (fun i _ => nonneg t i) total (i % count) index
  dsimp only [cost, vertex, label, count] at zero
  rw [(orb.heightVertex_spacePeriod odd mode maximum t).mod,
    (orb.heightVertex_spacePeriod odd mode maximum t).succ_mod,
    (orb.heightLabel_spacePeriod odd mode maximum t).mod] at zero
  exact (certificate _ _ _ (h t i)).2 zero

end RadiusThreeParity

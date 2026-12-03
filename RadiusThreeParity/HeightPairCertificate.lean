import RadiusThreeParity.HeightCertificate

namespace RadiusThreeParity

abbrev CatalogIndex := Array (Nat × HeightCatalog)

/-- Group catalog entries by a lookup key. Scans below check coverage of
the resulting index. Entries retain their order within each bucket. -/
def indexCatalog (classes : Nat) (catalog : HeightCatalog)
    (bucket : HeightVertex → HeightLabel → Nat) : CatalogIndex := Id.run do
  let mut groups : Std.TreeMap Nat HeightCatalog := {}
  for entry in catalog do
    let (p, _, e) := decodeHeightEdge classes entry
    groups := groups.alter (bucket p e) fun prev => some ((prev.getD #[]).push entry)
  return groups.toArray

def CatalogIndex.get (index : CatalogIndex) (key : Nat) : HeightCatalog :=
  ((searchArray index Prod.fst key).map Prod.snd).getD #[]

def pairInputKey (classes : Nat) (p : HeightVertex) (e : HeightLabel) : Nat :=
  2 * ((p.window % 2 ^ 14) * (8 * classes) + p.x.key classes) + e.word % 2

def pairOutputKey (classes : Nat) (p : HeightVertex) (e : HeightLabel) : Nat :=
  2 * (outputWord p.window 14 * (8 * classes) + p.y.key classes) + (localRule (e.word % 128)).toNat

theorem pairKey_eq {graph : HeightGraph} {p q : HeightVertex × HeightVertex} {e : HeightLabel × HeightLabel}
    (h : HeightPairGraph graph p q e) (classes : Nat) :
    pairOutputKey classes p.1 e.1 = pairInputKey classes p.2 e.2 := by
  obtain ⟨_, _, window, height, last⟩ := h
  unfold pairOutputKey pairInputKey
  rw [window, height, last]
  have eq : (e.2.word % 2 == 1).toNat = e.2.word % 2 := by
    by_cases h : e.2.word % 2 = 1
    · simp [h]
    · have zero : e.2.word % 2 = 0 := by omega
      simp [zero]
  rw [eq]

def pairBucketCheck (mode : HeightMode) (index : CatalogIndex) (p q : HeightVertex) (e : HeightLabel) : Bool :=
  (index.get (pairInputKey mode.classes p e)).contains mode.classes (p, q, e)

def searchPairs (mode : HeightMode) (index : CatalogIndex)
    (test : (HeightVertex × HeightVertex) → (HeightVertex × HeightVertex) → (HeightLabel × HeightLabel) → Bool)
    (p q : HeightVertex) (e : HeightLabel) : Bool :=
  (index.get (pairOutputKey mode.classes p e)).check mode.classes (fun p' q' e' =>
    test (p, p') (q, q') (e, e'))

theorem searchPairs_sound {mode : HeightMode} {index : CatalogIndex} {catalog : HeightCatalog}
    {test : (HeightVertex × HeightVertex) → (HeightVertex × HeightVertex) → (HeightLabel × HeightLabel) → Bool}
    (cover : catalog.check mode.classes (pairBucketCheck mode index) = true)
    (ok : catalog.check mode.classes (searchPairs mode index test) = true)
    {p q : HeightVertex × HeightVertex} {e : HeightLabel × HeightLabel}
    (edge : HeightPairGraph (catalog.graph mode.classes) p q e) : test p q e = true := by
  obtain ⟨first, second, sameWindow, sameHeight, sameBit⟩ := edge
  have covered := HeightCatalog.contains_sound (HeightCatalog.check_sound cover second)
  have keyEquality := pairKey_eq (graph := catalog.graph mode.classes)
    (p := p) (q := q) (e := e) ⟨first, second, sameWindow, sameHeight, sameBit⟩ mode.classes
  rw [← keyEquality] at covered
  exact HeightCatalog.check_sound (HeightCatalog.check_sound ok first) covered

def pairProjection (mode : HeightMode) (starts ends : HeightCatalog)
    (p q : HeightVertex × HeightVertex) (e : HeightLabel × HeightLabel) : Bool :=
  starts.contains mode.classes (p.1, q.1, e.1) && ends.contains mode.classes (p.2, q.2, e.2)

def pairClosure (mode : HeightMode) (before starts ends : HeightCatalog) (index : CatalogIndex)
    (level : (HeightVertex × HeightVertex) → Nat)
    (cover : before.check mode.classes (pairBucketCheck mode index) = true)
    (ok : before.check mode.classes (searchPairs mode index
      (twistEdgeCheck level (pairedTwist mode.classes) (pairProjection mode starts ends))) = true) :
    TwistedPruning (pairedTwist mode.classes) (HeightPairGraph (before.graph mode.classes))
      (fun p q e => starts.graph mode.classes p.1 q.1 e.1 ∧ ends.graph mode.classes p.2 q.2 e.2) :=
  twistPruning _ level _ (fun _ _ _ => searchPairs_sound cover ok) (fun _ _ _ h =>
    ⟨HeightCatalog.contains_sound (Bool.and_eq_true_iff.mp h).1,
     HeightCatalog.contains_sound (Bool.and_eq_true_iff.mp h).2⟩)

theorem HeightTrace.closeCatalog {orb : MovingOrbit n} {mode : HeightMode} {maximum : Int}
    {before after starts ends : HeightCatalog} (h : HeightTrace (before.graph mode.classes) orb mode maximum)
    (odd : (n + 1) % 2 = 1) (valid : mode.validRange (2 * maximum - orb.center 0))
    (center : ∀ t, orb.center t = orb.center 0) (upper : ∀ t i, orb.height t i ≤ maximum)
    (paired : TwistedPruning (pairedTwist mode.classes) (HeightPairGraph (before.graph mode.classes))
      (fun p q e => starts.graph mode.classes p.1 q.1 e.1 ∧ ends.graph mode.classes p.2 q.2 e.2))
    (startToAfter : ∀ p q e, starts.graph mode.classes p q e → ends.graph mode.classes p q e →
      after.graph mode.classes p q e) : HeightTrace (after.graph mode.classes) orb mode maximum := by
  refine h.closePairs (kept := after.graph mode.classes) odd valid center upper _ paired ?_
  intro p q e ⟨_, _, _, a, _⟩ ⟨_, _, _, _, b⟩
  exact startToAfter p q e a b

/-- Check a projection merge using the catalogue of the possible first edges. -/
def projectionMerge (mode : HeightMode) (ends after : HeightCatalog) (p q : HeightVertex) (e : HeightLabel) : Bool :=
  !ends.contains mode.classes (p, q, e) || after.contains mode.classes (p, q, e)

theorem projectionMerge_sound (mode : HeightMode) (starts ends after : HeightCatalog)
    (lookupEnds : ends.check mode.classes (fun p q e => ends.contains mode.classes (p, q, e)) = true)
    (ok : starts.check mode.classes (projectionMerge mode ends after) = true) :
    ∀ p q e, starts.graph mode.classes p q e → ends.graph mode.classes p q e → after.graph mode.classes p q e := by
  intro p q e hs he
  have lookup := HeightCatalog.check_sound lookupEnds he
  have merged := HeightCatalog.check_sound ok hs
  apply HeightCatalog.contains_sound
  simpa [projectionMerge, lookup] using merged

def certifiedHeightWeight (m classes : Nat) (topWeight : Int) (weight : Nat → Int) : HeightWeight :=
  fun word state mark =>
    let size := 2 ^ m
    let start := 8 * size * classes
    let height := if state.parity then classes - 1 - state.deficit else state.deficit
    let site := size * (2 * classes * state.scanner + height) + word
    let level := start + height
    let marker := start + classes + (if mark ≠ 0 then 1 + word + size * height else 0)
    weight site + weight level + weight marker + (if mark = 2 then topWeight else 0)

end RadiusThreeParity

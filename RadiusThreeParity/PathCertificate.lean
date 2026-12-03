import RadiusThreeParity.HeightPairCertificate

namespace RadiusThreeParity

inductive HeightWalk (graph : HeightGraph) : HeightVertex → List HeightEdge → Prop where
  | nil (p) : HeightWalk graph p []
  | cons {p q e edges} : graph p q e → HeightWalk graph q edges → HeightWalk graph p ((p, q, e) :: edges)

def outgoingCoverage (classes : Nat) (index : CatalogIndex) (p q : HeightVertex) (e : HeightLabel) : Bool :=
  (index.get (p.key classes)).contains classes (p, q, e)

/-- Check all walks of the specified length from a source. -/
def scanWalk (classes : Nat) (index : CatalogIndex) (test : List HeightEdge → Bool) :
    Nat → HeightVertex → List HeightEdge → Bool
  | 0, _, prefixRev => test prefixRev.reverse
  | count + 1, source, prefixRev => (index.get (source.key classes)).check classes fun p q e =>
      if p = source then scanWalk classes index test count q ((p, q, e) :: prefixRev) else true

theorem scanWalk_sound {classes : Nat} {catalog : HeightCatalog} {index : CatalogIndex}
    (coverage : catalog.check classes (outgoingCoverage classes index) = true)
    {test : List HeightEdge → Bool} {p : HeightVertex} {edges : List HeightEdge}
    (walk : HeightWalk (catalog.graph classes) p edges) (prefixRev : List HeightEdge)
    (checked : scanWalk classes index test edges.length p prefixRev = true) :
    test (prefixRev.reverse ++ edges) = true := by
  induction walk generalizing prefixRev with
  | nil p => simpa [scanWalk] using checked
  | @cons p q e edges edge rest ih =>
    have found := HeightCatalog.contains_sound (HeightCatalog.check_sound coverage edge)
    have selected := HeightCatalog.check_sound checked found
    simp only [if_pos rfl] at selected
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih ((p, q, e) :: prefixRev) selected

def scanFromEdges (classes : Nat) (index : CatalogIndex) (length : Nat)
    (select : HeightVertex → HeightLabel → Bool) (test : List HeightEdge → Bool)
    (p q : HeightVertex) (e : HeightLabel) : Bool :=
  if select p e then scanWalk classes index test length q [(p, q, e)] else true

theorem scanFromEdges_sound {classes : Nat} {catalog : HeightCatalog} {index : CatalogIndex}
    {select : HeightVertex → HeightLabel → Bool} {test : List HeightEdge → Bool}
    (coverage : catalog.check classes (outgoingCoverage classes index) = true)
    {length : Nat} (verified : catalog.check classes (scanFromEdges classes index length select test) = true)
    {p q : HeightVertex} {e : HeightLabel} {rest : List HeightEdge}
    (edge : catalog.graph classes p q e) (active : select p e = true)
    (walk : HeightWalk (catalog.graph classes) q rest) (size : rest.length = length) :
    test ((p, q, e) :: rest) = true := by
  have passed := HeightCatalog.check_sound verified edge
  simp only [scanFromEdges, active, if_true, ← size] at passed
  exact scanWalk_sound coverage walk [(p, q, e)] passed

noncomputable def MovingOrbit.path (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int) (t : Nat) :
    Nat → Nat → List HeightEdge
  | _, 0 => []
  | i, k + 1 => (orb.heightVertex mode maximum t i, orb.heightVertex mode maximum t (i + 1),
    orb.heightLabel mode maximum t i) :: orb.path mode maximum t (i + 1) k

theorem MovingOrbit.path_length (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int) (t i k : Nat) :
    (orb.path mode maximum t i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [MovingOrbit.path, List.length_cons, ih]

theorem MovingOrbit.path_walk {graph : HeightGraph} {orb : MovingOrbit n} {mode : HeightMode} {maximum : Int}
    (trace : HeightTrace graph orb mode maximum) (t i k : Nat) :
    HeightWalk graph (orb.heightVertex mode maximum t i) (orb.path mode maximum t i k) := by
  induction k generalizing i with
  | zero => exact .nil _
  | succ k ih => exact .cons (trace t i) (ih (i + 1))

theorem MovingOrbit.path_at (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int) (t i len offset : Nat)
    (within : offset < len) : (orb.path mode maximum t i len)[offset]? =
      some (orb.heightVertex mode maximum t (i + offset), orb.heightVertex mode maximum t (i + offset + 1),
        orb.heightLabel mode maximum t (i + offset)) := by
  induction len generalizing i offset with
  | zero => omega
  | succ k ih =>
    cases offset with
    | zero => rfl
    | succ offset =>
      simp only [MovingOrbit.path, List.getElem?_cons_succ]
      rw [ih (i + 1) offset (by omega), Nat.add_right_comm i 1 offset]
      rfl

def departureBool (state : HeightState) (marker : Nat) : Bool := state.deficit == 0 && marker == 2

theorem departureBool_iff {state : HeightState} {marker : Nat} :
    departureBool state marker = true ↔ (state.deficit = 0 ∧ marker = 2) := by
  simp [departureBool]

end RadiusThreeParity

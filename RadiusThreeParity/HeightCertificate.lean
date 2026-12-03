import RadiusThreeParity.HeightRestrictions
import RadiusThreeParity.RunCertificate

namespace RadiusThreeParity

/-- A sorted array lookup. Successful lookups are checked against the actual returned entry. -/
def searchIndex (entries : Array α) (keyOf : α → Nat) (target : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match entries[mid]? with
      | none => none
      | some entry =>
        let key := keyOf entry
        if key = target then some mid
        else if key < target then searchIndex entries keyOf target fuel (mid + 1) hi
        else searchIndex entries keyOf target fuel lo mid
    else none

def searchArray (entries : Array α) (keyOf : α → Nat) (target : Nat) : Option α := do
  let i ← searchIndex entries keyOf target (entries.size.log2 + 2) 0 entries.size
  entries[i]?

theorem searchArray_mem {entries : Array α} {keyOf : α → Nat} {target : Nat} {entry : α}
    (h : searchArray entries keyOf target = some entry) : entry ∈ entries := by
  unfold searchArray at h
  cases hs : searchIndex entries keyOf target (entries.size.log2 + 2) 0 entries.size
  · simp [hs] at h
  · simp [hs] at h
    exact Array.mem_of_getElem? h

def HeightState.key (classes : Nat) (s : HeightState) : Nat :=
  (2 * s.scanner + s.parity.toNat) * classes + s.deficit

def HeightState.decode (classes key : Nat) : HeightState :=
  ⟨key / classes / 2, key / classes % 2 == 1, key % classes⟩

def HeightVertex.key (classes : Nat) (v : HeightVertex) : Nat :=
  let base := 8 * classes
  (v.window * base + v.x.key classes) * base + v.y.key classes

def HeightVertex.decode (classes key : Nat) : HeightVertex :=
  let base := 8 * classes
  ⟨key / base / base, HeightState.decode classes (key / base % base), HeightState.decode classes (key % base)⟩

abbrev HeightEdge := HeightVertex × HeightVertex × HeightLabel

def heightVertexBase (classes : Nat) : Nat := (2 ^ 20) * (8 * classes) ^ 2

/-- The label's 21-bit word already contains both 20-bit vertex windows. -/
def heightEdgeKey (classes : Nat) (edge : HeightEdge) : Nat :=
  let (p, q, e) := edge
  let b := 8 * classes
  let source := (e.word * b + p.x.key classes) * b + p.y.key classes
  let target := (source * b + q.x.key classes) * b + q.y.key classes
  (target * 3 + e.xMarker) * 3 + e.yMarker

def decodeHeightEdge (classes key : Nat) : HeightEdge :=
  let b := 8 * classes
  let states := key / 9
  let src := states / b / b
  let word := src / b / b
  let vertex (window packed : Nat) : HeightVertex :=
    ⟨window, HeightState.decode classes (packed / b % b), HeightState.decode classes (packed % b)⟩
  (vertex (word / 2) src, vertex (word % 2 ^ 20) states, ⟨word, key / 3 % 3, key % 3⟩)

abbrev HeightCatalog := Array Nat

def HeightCatalog.graph (catalog : HeightCatalog) (classes : Nat) : HeightGraph :=
  fun p q e => ∃ key ∈ catalog, decodeHeightEdge classes key = (p, q, e)

def HeightCatalog.contains (catalog : HeightCatalog) (classes : Nat) (edge : HeightEdge) : Bool :=
  match searchArray catalog id (heightEdgeKey classes edge) with
  | some key => decide (decodeHeightEdge classes key = edge)
  | none => false

theorem HeightCatalog.contains_sound {catalog : HeightCatalog} {classes : Nat} {p q : HeightVertex} {e : HeightLabel}
    (h : catalog.contains classes (p, q, e) = true) : catalog.graph classes p q e := by
  unfold HeightCatalog.contains at h
  split at h
  · rename_i key found
    exact ⟨key, searchArray_mem found, of_decide_eq_true h⟩
  · contradiction

def HeightCatalog.check (catalog : HeightCatalog) (classes : Nat)
    (test : HeightVertex → HeightVertex → HeightLabel → Bool) : Bool :=
  catalog.all (fun key => let (p, q, e) := decodeHeightEdge classes key; test p q e)

theorem HeightCatalog.check_sound {catalog : HeightCatalog} {classes : Nat}
    {test : HeightVertex → HeightVertex → HeightLabel → Bool} (h : catalog.check classes test = true)
    {p q : HeightVertex} {e : HeightLabel} (edge : catalog.graph classes p q e) : test p q e = true := by
  obtain ⟨k, hk, decode⟩ := edge
  have checked := Array.all_eq_true'.mp h k hk
  simpa only [decode] using checked

def decodeHeightCatalog (encoded : String) : HeightCatalog :=
  if encoded.isEmpty then #[] else ((encoded.splitOn ",").map readHex).toArray

def decodeDelta (encoded : String) : Array Nat :=
  if encoded.isEmpty then #[] else
    ((encoded.splitOn ",").foldl (fun (prev, out) item =>
      let next := prev + readHex item
      (next, out.push next)) (0, #[])).2

def decodeSelection (base : HeightCatalog) (encoded : String) : HeightCatalog :=
  let blocks := decodeHeightCatalog encoded
  (Array.range base.size).filterMap fun i =>
    if (blocks[i / 128]?.getD 0) / 2 ^ (i % 128) % 2 = 1 then base[i]? else none

/-- Delete the listed positions from a parent catalog. -/
def deletePositions (base : HeightCatalog) (encoded : String) : HeightCatalog := Id.run do
  let removed := decodeDelta encoded
  let mut next := 0
  let mut kept := #[]
  for i in [:base.size] do
    if removed[next]? == some i then next := next + 1
    else kept := kept.push base[i]!
  return kept

def sparseValues (encoded : String) : Array (Nat × Nat) :=
  ((encoded.splitOn ",").filterMap fun row =>
    match row.splitOn ":" with
    | [k, v] => some (readHex k, readHex v)
    | _ => none).toArray

def sparseNat (table : Array (Nat × Nat)) (key : Nat) : Nat :=
  ((searchArray table Prod.fst key).map Prod.snd).getD 0

def sparseInt (table : Array (Nat × Nat)) (key : Nat) : Int :=
  let v := sparseNat table key
  if v % 2 = 0 then Int.ofNat (v / 2) else -Int.ofNat (v / 2)

def liftCheck (mode : HeightMode) (current : RunVertex → Int) (catalog : HeightCatalog)
    (p q : RunVertex) (e : RunLabel) : Bool :=
  allBits (fun code =>
    let r := mode.representative
    let parity := code % 2 == 1
    let x0 := Int.ofNat (code / 2)
    let y0 := x0 - phaseValue parity (current p)
    let x1 := x0 - phaseValue parity (markerCharge e.xMarker e.word)
    let y1 := x1 + phaseValue parity (current q)
    if x0 ≤ r ∧ 0 ≤ y0 ∧ y0 ≤ r ∧ 0 ≤ x1 ∧ x1 ≤ r ∧ 0 ≤ y1 ∧ y1 ≤ r ∧
       y1 = y0 - phaseValue parity (markerCharge e.yMarker (outputWord e.word 15)) then
      catalog.contains mode.classes (makeHeightVertex mode r p parity x0 y0,
        makeHeightVertex mode r q (!parity) x1 y1, makeHeightLabel mode r e x0 y0 x1 y1)
    else true) 5 0

theorem liftCheck_sound (mode : HeightMode) (width : mode.representative ≤ 9)
    (current : RunVertex → Int) (catalog : HeightCatalog) (allow : Nat → Bool)
    (before : RunVertex → RunVertex → RunLabel → Bool)
    (ok : runCheck allow (fun p q e => !before p q e || liftCheck mode current catalog p q e) = true) :
    ∀ p q e, liftHeightGraph (filterRun allow before) current mode p q e → catalog.graph mode.classes p q e := by
  intro p q e edge
  obtain ⟨p0, q0, e0, parity, x0, base, xLow, xHigh, yLow, yHigh, x'Low, x'High, y'Low, y'High, exactY,
    hp, hq, he⟩ := edge
  have checked := runCheck_sound ok base.1
  simp only [base.2, Bool.not_true, Bool.false_or] at checked
  let code := 2 * x0.toNat + parity.toNat
  have value : Int.ofNat (code / 2) = x0 := by
    have eq : code / 2 = x0.toNat := by dsimp [code]; cases parity <;> simp <;> omega
    rw [eq]
    exact Int.toNat_of_nonneg xLow
  have phase : (code % 2 == 1) = parity := by dsimp [code]; cases parity <;> simp <;> omega
  have fits : code < 2 ^ 5 := by dsimp [code]; cases parity <;> simp <;> omega
  have h := allBits_zero checked fits
  dsimp only at h
  rw [value, phase, if_pos ⟨xHigh, yLow, yHigh, x'Low, x'High, y'Low, y'High, exactY⟩,
    ← hp, ← hq, ← he] at h
  exact HeightCatalog.contains_sound h

def twistEdgeCheck (level : α → Nat) (twist : α → α) (after : α → α → β → Bool)
    (p q : α) (e : β) : Bool :=
  decide (level p ≤ level q) && (decide (level p ≠ level (twist p)) || WordPruneData.active (level p)) &&
    (decide (level p ≠ level q) || !WordPruneData.active (level p) || after p q e)

def twistPruning {graph kept : α → α → β → Prop} (twist : α → α) (level : α → Nat) (test : α → α → β → Bool)
    (checked : ∀ p q e, graph p q e → twistEdgeCheck level twist test p q e = true)
    (keeps : ∀ p q e, test p q e = true → kept p q e) : TwistedPruning twist graph kept := by
  have parts p q e (edge : graph p q e) := checked p q e edge
  simp only [twistEdgeCheck, Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq, Bool.not_eq_true'] at parts
  exact {
    level := level
    active := fun l => WordPruneData.active l = true
    ordered := fun edge => (parts _ _ _ edge).1.1
    supported := fun edge eq => (parts _ _ _ edge).1.2.resolve_left (fun ne => ne eq)
    retain := fun edge eq yes => keeps _ _ _
      ((parts _ _ _ edge).2.resolve_left (fun h => h.elim (fun ne => ne eq)
        (fun no => Bool.noConfusion (yes.symm.trans no))))
  }

def heightPruning (mode : HeightMode) (before after : HeightCatalog) (level : HeightVertex → Nat)
    (ok : before.check mode.classes (twistEdgeCheck level (HeightVertex.reflect mode.classes)
      (fun p q e => after.contains mode.classes (p, q, e))) = true) :
    TwistedPruning (HeightVertex.reflect mode.classes) (before.graph mode.classes) (after.graph mode.classes) :=
  twistPruning _ level _ (fun _ _ _ => HeightCatalog.check_sound ok) (fun _ _ _ => HeightCatalog.contains_sound)

def heightRankCheck (mode : HeightMode) (m : Nat) (weight : HeightWeight) (pot : HeightVertex → Int)
    (after : HeightCatalog) (p q : HeightVertex) (e : HeightLabel) : Bool :=
  let cost := heightEdgeCost m weight p e + pot p - pot q
  decide (0 ≤ cost) && (decide (cost ≠ 0) || after.contains mode.classes (p, q, e))

theorem heightRankCheck_sound (mode : HeightMode) (m : Nat) (weight : HeightWeight) (pot : HeightVertex → Int)
    (before after : HeightCatalog) (ok : before.check mode.classes (heightRankCheck mode m weight pot after) = true) :
    ∀ p q e, before.graph mode.classes p q e →
      0 ≤ heightEdgeCost m weight p e + pot p - pot q ∧
      (heightEdgeCost m weight p e + pot p - pot q = 0 → after.graph mode.classes p q e) := by
  intro p q e h
  have b := HeightCatalog.check_sound ok h
  simp [heightRankCheck] at b
  exact ⟨b.1, fun eq => HeightCatalog.contains_sound (b.2.resolve_left (fun ne => ne eq))⟩

end RadiusThreeParity

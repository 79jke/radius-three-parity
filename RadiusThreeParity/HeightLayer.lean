import RadiusThreeParity.HeightOrbit

namespace RadiusThreeParity

inductive HeightMode where
  | exact (range : Nat)
  | saturated
  deriving DecidableEq, Repr

def HeightMode.representative : HeightMode → Int
  | .exact r => Int.ofNat r
  | .saturated => 9

def HeightMode.classes : HeightMode → Nat
  | .exact r => r + 1
  | .saturated => 3

def HeightMode.validRange (mode : HeightMode) (range : Int) : Prop :=
  match mode with
  | .exact r => range = Int.ofNat r ∧ 0 < range
  | .saturated => 4 ≤ range

def HeightMode.classOf (mode : HeightMode) (range deficit : Int) : Nat :=
  match mode with
  | .exact _ => deficit.toNat
  | .saturated => saturatedClass range deficit

theorem HeightMode.choose (range : Int) (positive : 0 < range) :
    ∃ mode : HeightMode, mode.validRange range ∧
      (mode = .exact 1 ∨ mode = .exact 2 ∨ mode = .exact 3 ∨ mode = .saturated) := by
  by_cases large : 4 ≤ range
  · exact ⟨.saturated, large, Or.inr (Or.inr (Or.inr rfl))⟩
  · have cases' : range = 1 ∨ range = 2 ∨ range = 3 := by omega
    rcases cases' with h | h | h
    · exact ⟨.exact 1, ⟨h, positive⟩, Or.inl rfl⟩
    · exact ⟨.exact 2, ⟨h, positive⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨.exact 3, ⟨h, positive⟩, Or.inr (Or.inr (Or.inl rfl))⟩

theorem HeightMode.classOf_zero {mode : HeightMode} {range deficit : Int} (h : 0 ≤ deficit) :
    mode.classOf range deficit = 0 ↔ deficit = 0 := by
  cases mode with
  | exact r => change deficit.toNat = 0 ↔ deficit = 0; omega
  | saturated => simp only [HeightMode.classOf, saturatedClass]; split <;> (try split) <;> simp_all

theorem HeightMode.classOf_reflect {mode : HeightMode} {range deficit : Int}
    (valid : mode.validRange range) (below : 0 ≤ deficit ∧ deficit ≤ range) :
    mode.classOf range (range - deficit) = mode.classes - 1 - mode.classOf range deficit := by
  cases mode with
  | exact r =>
    have eq : range = (r : Int) := valid.1
    change (range - deficit).toNat = r + 1 - 1 - deficit.toNat
    calc
      (range - deficit).toNat = ((r : Int) - (deficit.toNat : Int)).toNat := by
        rw [eq, Int.toNat_of_nonneg below.1]
      _ = r + 1 - 1 - deficit.toNat := by rw [Int.toNat_sub, Nat.add_sub_cancel]
  | saturated =>
    have large : 4 ≤ range := valid
    by_cases low : deficit = 0
    · have notTop : deficit ≠ range := by omega
      have reflected : range - deficit = range := by omega
      have notBottom : range ≠ 0 := by omega
      simp [HeightMode.classOf, HeightMode.classes, saturatedClass, low, reflected, notBottom]
    by_cases high : deficit = range
    · have reflected : range - deficit = 0 := by omega
      have notBottom : range ≠ 0 := by omega
      simp [HeightMode.classOf, HeightMode.classes, saturatedClass, low, high, reflected, notBottom]
    · have nl : range - deficit ≠ 0 := by omega
      have nh : range - deficit ≠ range := by omega
      simp [HeightMode.classOf, HeightMode.classes, saturatedClass, low, high, nl, nh]

def phaseBit (i : Nat) : Bool := decide (i % 2 = 1)

def phaseValue (parity : Bool) (z : Int) : Int := if parity then -z else z

theorem phaseValue_eq (i : Nat) (z : Int) : phaseValue (phaseBit i) z = phase i z := by
  unfold phaseValue phaseBit phase
  by_cases even : i % 2 = 0
  · simp [even, show i % 2 ≠ 1 by omega]
  · simp [even, show i % 2 = 1 by omega]

theorem phaseBit_shift (i k : Nat) (odd : k % 2 = 1) : phaseBit (i + k) = !phaseBit i := by
  unfold phaseBit
  by_cases h : i % 2 = 1
  · simp [h, show (i + k) % 2 ≠ 1 by omega]
  · simp [h, show (i + k) % 2 = 1 by omega]

structure HeightState where
  scanner : Nat
  parity : Bool
  deficit : Nat
  deriving DecidableEq, Repr

structure HeightVertex where
  window : Nat
  x : HeightState
  y : HeightState
  deriving DecidableEq, Repr

structure HeightLabel where
  word : Nat
  xMarker : Nat
  yMarker : Nat
  deriving DecidableEq, Repr

abbrev HeightGraph := HeightVertex → HeightVertex → HeightLabel → Prop

def HeightState.reflect (classes : Nat) (state : HeightState) : HeightState :=
  ⟨state.scanner, !state.parity, classes - 1 - state.deficit⟩

def HeightVertex.reflect (classes : Nat) (vertex : HeightVertex) : HeightVertex :=
  ⟨vertex.window, vertex.x.reflect classes, vertex.y.reflect classes⟩

def heightMarker (marker : Bool) (before after : Nat) : Nat :=
  if marker then if before = 0 ∨ after = 0 then 2 else 1 else 0

def makeHeightVertex (mode : HeightMode) (range : Int) (base : RunVertex) (parity : Bool)
    (x y : Int) : HeightVertex :=
  ⟨base.window, ⟨base.xState, parity, mode.classOf range x⟩,
    ⟨base.yState, parity, mode.classOf range y⟩⟩

def makeHeightLabel (mode : HeightMode) (range : Int) (base : RunLabel) (x0 y0 x1 y1 : Int) : HeightLabel :=
  ⟨base.word, heightMarker base.xMarker (mode.classOf range x0) (mode.classOf range x1),
    heightMarker base.yMarker (mode.classOf range y0) (mode.classOf range y1)⟩

/-- Local height edges from the signed current and the bounded representative range. -/
def liftHeightGraph (base : RunGraph) (current : RunVertex → Int) (mode : HeightMode) : HeightGraph :=
  fun source target label => ∃ (p q : RunVertex) (e : RunLabel) (parity : Bool) (x0 : Int),
    let r := mode.representative
    let y0 := x0 - phaseValue parity (current p)
    let x1 := x0 - phaseValue parity (markerCharge e.xMarker e.word)
    let y1 := x1 + phaseValue parity (current q)
    base p q e ∧ 0 ≤ x0 ∧ x0 ≤ r ∧ 0 ≤ y0 ∧ y0 ≤ r ∧ 0 ≤ x1 ∧ x1 ≤ r ∧ 0 ≤ y1 ∧ y1 ≤ r ∧
      y1 = y0 - phaseValue parity (markerCharge e.yMarker (outputWord e.word 15)) ∧
      source = makeHeightVertex mode r p parity x0 y0 ∧
      target = makeHeightVertex mode r q (!parity) x1 y1 ∧
      label = makeHeightLabel mode r e x0 y0 x1 y1

noncomputable def MovingOrbit.heightVertex (orb : MovingOrbit n) (mode : HeightMode)
    (maximum : Int) (time pos : Nat) : HeightVertex :=
  makeHeightVertex mode (2 * maximum - orb.center 0) (runVertex (orb.row time) pos) (phaseBit pos)
    (orb.deficit maximum time pos) (orb.deficit maximum (time + 1) pos)

noncomputable def MovingOrbit.heightLabel (orb : MovingOrbit n) (mode : HeightMode)
    (maximum : Int) (time pos : Nat) : HeightLabel :=
  makeHeightLabel mode (2 * maximum - orb.center 0) (runLabel (orb.row time) pos)
    (orb.deficit maximum time pos) (orb.deficit maximum (time + 1) pos)
    (orb.deficit maximum time (pos + 1)) (orb.deficit maximum (time + 1) (pos + 1))

def HeightTrace (graph : HeightGraph) (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int) : Prop :=
  ∀ t i, graph (orb.heightVertex mode maximum t i) (orb.heightVertex mode maximum t (i + 1))
    (orb.heightLabel mode maximum t i)

private theorem charge_bound (marker : Bool) (word : Nat) :
    -1 ≤ markerCharge marker word ∧ markerCharge marker word ≤ 1 := by
  unfold markerCharge markerSign
  split <;> (try split) <;> omega

private theorem phaseValue_bound (parity : Bool) {z b : Int} (h : -b ≤ z ∧ z ≤ b) :
    -b ≤ phaseValue parity z ∧ phaseValue parity z ≤ b := by
  unfold phaseValue
  split <;> omega

theorem HeightMode.translateQuad (mode : HeightMode) {range : Int} (valid : mode.validRange range)
    (z : Bool × Bool → Int) (bounds : ∀ i, 0 ≤ z i ∧ z i ≤ range)
    (diameter : ∀ i j, z i - z j ≤ 3) :
    ∃ shift : Int, ∀ i, 0 ≤ z i + shift ∧ z i + shift ≤ mode.representative ∧
      mode.classOf range (z i) = mode.classOf mode.representative (z i + shift) := by
  cases mode with
  | exact r =>
    have eq : range = Int.ofNat r := valid.1
    subst range
    exact ⟨0, fun i => by simpa [HeightMode.representative] using bounds i⟩
  | saturated => exact saturate_height z range valid bounds diameter

theorem MovingOrbit.liftHeight (orb : MovingOrbit n) {base : RunGraph} (live : RecurrentRunTrace base n)
    (odd : (n + 1) % 2 = 1) (current : RunVertex → Int)
    (chargeLaw : ∀ p q e, base p q e →
      current p + current q = markerCharge e.xMarker e.word - markerCharge e.yMarker (outputWord e.word 15))
    (small : ∀ p q e, base p q e → (-2 ≤ current p ∧ current p ≤ 2) ∧ (-2 ≤ current q ∧ current q ≤ 2))
    (maximum : Int) (upper : ∀ t i, orb.height t i ≤ maximum)
    (mode : HeightMode) (valid : mode.validRange (2 * maximum - orb.center 0)) :
    HeightTrace (liftHeightGraph base current mode) orb mode maximum := by
  have currentLaw t i : current (runVertex (orb.row t) i) + current (runVertex (orb.row t) (i + 1)) =
      chargeRow (orb.row t) i - chargeRow (orb.row (t + 1)) i :=
    runTrace_current (live _ (orb.recurrent t)) current chargeLaw i
  have center : ∀ t, orb.center t = orb.center 0 := orb.center_constant odd current currentLaw
  intro t i
  let p := runVertex (orb.row t) i
  let q := runVertex (orb.row t) (i + 1)
  let e := runLabel (orb.row t) i
  let parity := phaseBit i
  let x0 := orb.deficit maximum t i
  let y0 := orb.deficit maximum (t + 1) i
  let x1 := orb.deficit maximum t (i + 1)
  let y1 := orb.deficit maximum (t + 1) (i + 1)
  have edge : base p q e := live _ (orb.recurrent t) i
  have relY0 : y0 = x0 - phaseValue parity (current p) := by
    rw [phaseValue_eq]
    exact orb.deficit_current odd current currentLaw maximum t i
  have relX1 : x1 = x0 - phaseValue parity (markerCharge e.xMarker e.word) := by
    rw [phaseValue_eq]
    exact orb.deficit_spaceStep maximum t i
  have relY1 : y1 = x1 + phaseValue parity (current q) := by
    have h := orb.deficit_current odd current currentLaw maximum t (i + 1)
    change y1 = x1 - phase (i + 1) (current q) at h
    rw [phase_succ] at h
    rw [phaseValue_eq]
    omega
  have relYStep : y1 = y0 - phaseValue parity (markerCharge e.yMarker (outputWord e.word 15)) := by
    have h := orb.deficit_spaceStep maximum (t + 1) i
    rw [orb.next t, chargeRow_eq] at h
    rw [phaseValue_eq]
    exact h
  let four (b : Bool × Bool) : Int :=
    match b with
    | (false, false) => x0
    | (true, false) => y0
    | (false, true) => x1
    | (true, true) => y1
  have bounds b : 0 ≤ four b ∧ four b ≤ 2 * maximum - orb.center 0 := by
    obtain ⟨a, b⟩ := b
    cases a <;> cases b
    · exact orb.deficit_bounds odd center maximum upper t i
    · exact orb.deficit_bounds odd center maximum upper t (i + 1)
    · exact orb.deficit_bounds odd center maximum upper (t + 1) i
    · exact orb.deficit_bounds odd center maximum upper (t + 1) (i + 1)
  have diam a b : four a - four b ≤ 3 := by
    have bp := phaseValue_bound parity (small p q e edge).1
    have bq := phaseValue_bound parity (small p q e edge).2
    have bm := phaseValue_bound parity (charge_bound e.xMarker e.word)
    have bym := phaseValue_bound parity (charge_bound e.yMarker (outputWord e.word 15))
    obtain ⟨a, b₀⟩ := a
    obtain ⟨c, d⟩ := b
    cases a <;> cases b₀ <;> cases c <;> cases d <;> change _ ≤ _ <;> dsimp only [four] <;> omega
  obtain ⟨shift, hshift⟩ := mode.translateQuad valid four bounds diam
  have hx0 := hshift (false, false)
  have hy0 := hshift (true, false)
  have hx1 := hshift (false, true)
  have hy1 := hshift (true, true)
  dsimp only [four] at hx0 hy0 hx1 hy1
  refine ⟨p, q, e, parity, x0 + shift, ?_⟩
  dsimp only
  rw [show x0 + shift - phaseValue parity (current p) = y0 + shift by omega,
    show x0 + shift - phaseValue parity (markerCharge e.xMarker e.word) = x1 + shift by omega,
    show x1 + shift + phaseValue parity (current q) = y1 + shift by omega]
  refine ⟨edge, hx0.1, hx0.2.1, hy0.1, hy0.2.1, hx1.1, hx1.2.1, hy1.1, hy1.2.1, by omega, ?_, ?_, ?_⟩
  · change makeHeightVertex mode _ p parity x0 y0 = _
    simp only [makeHeightVertex, hx0.2.2, hy0.2.2]
  · have parityNext := phaseBit_shift i 1 (by decide)
    change makeHeightVertex mode _ q (phaseBit (i + 1)) x1 y1 = _
    simp only [makeHeightVertex, parityNext, hx1.2.2, hy1.2.2]
    rfl
  · change makeHeightLabel mode _ e x0 y0 x1 y1 = _
    simp only [makeHeightLabel, hx0.2.2, hy0.2.2, hx1.2.2, hy1.2.2]

end RadiusThreeParity

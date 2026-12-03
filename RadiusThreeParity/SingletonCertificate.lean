import RadiusThreeParity.DepartureCertificate

namespace RadiusThreeParity

def packetWidth (word : Nat) : Nat := if word = 5 then 1 else 2

def singletonStart (p : HeightVertex) (e : HeightLabel) : Bool := singletonDeparture p.x e.xMarker

def singletonPathCheck (path : List HeightEdge) : Bool :=
  match path[0]?, path[5]? with
  | some first, some last =>
    decide (first.2.2.word = 5 ∨ first.2.2.word = 13) &&
    (List.range 5).all (fun k => pathX path (k + 1)) && singletonDeparture last.1.y last.2.2.yMarker
  | _, _ => false

def MovingOrbit.singletonAt (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int) (t i : Nat) : Prop :=
  singletonStart (orb.heightVertex mode maximum t i) (orb.heightLabel mode maximum t i) = true

noncomputable def MovingOrbit.packetMeasure (orb : MovingOrbit n) (t i : Nat) : Nat × Int :=
  let w := packetWidth (runLabel (orb.row t) i).word
  (0, (runLength (orb.row t) (i + 20 - (w + 1) - 1) : Int) + (w : Int))

theorem MovingOrbit.packetMeasure_spacePeriod (orb : MovingOrbit n) (t : Nat) :
    SeqPeriod (orb.packetMeasure t) (n + 1) := by
  intro i
  unfold MovingOrbit.packetMeasure
  rw [runLabel_period (orb.row t) i]
  let w := packetWidth (runLabel (orb.row t) i).word
  have le : w ≤ 2 := by unfold w packetWidth; split <;> omega
  have atIndex : i + (n + 1) + 20 - (w + 1) - 1 = (i + 20 - (w + 1) - 1) + (n + 1) := by omega
  change (0, (runLength (orb.row t) (i + (n + 1) + 20 - (w + 1) - 1) : Int) + (w : Int)) = _
  rw [atIndex, runLength_period]

theorem MovingOrbit.packetMeasure_timePeriod (orb : MovingOrbit n) (i : Nat) :
    SeqPeriod (fun t => orb.packetMeasure t i) orb.period := by
  intro t
  change orb.packetMeasure (t + orb.period) i = orb.packetMeasure t i
  unfold MovingOrbit.packetMeasure
  rw [orb.timePeriod t]

private theorem packet_from_window {row : Row n} {i word : Nat} (late : n + 18 ≤ i)
    (inputWord : readWord (cell row) i 21 = word) (shape : word = 5 ∨ word = 13)
    (follows : ∀ k < 5, cell row (i + 21 + k) = true) :
    let w := packetWidth word
    let b := i + 20 - (w + 1)
    let length := runLength row (b - 1)
    17 ≤ length ∧ ZeroRun row (b - length) b ∧
      readWord (cell row) (b - 6) (13 + w) = if w = 1 then 191 else 447 := by
  let w := packetWidth word
  let b := i + 20 - (w + 1)
  change 17 ≤ runLength row (b - 1) ∧ ZeroRun row (b - runLength row (b - 1)) b ∧ _
  have widths : w = 1 ∨ w = 2 := by dsimp [w, packetWidth]; split <;> simp_all
  have wlo : 1 ≤ w := by omega
  have whi : w ≤ 2 := by omega
  have bEq : b = i + 20 - (w + 1) := rfl
  have digit (offset : Nat) (fit : offset < 21) : (cell row (i + 20 - offset)).toNat = word / 2 ^ offset % 2 := by
    have h := readWord_bit (cell row) i 21 offset fit
    rw [inputWord, show i + (21 - 1 - offset) = i + 20 - offset by omega] at h
    exact h.symm
  have atBoundary : cell row b = true := by
    have h := digit (w + 1) (by omega)
    have rhs : word / 2 ^ (w + 1) % 2 = 1 := by rcases shape with rfl | rfl <;> decide
    rw [rhs, ← bEq] at h
    cases q : cell row b <;> simp_all
  have oldZeros (pos : Nat) (lo : b - 17 ≤ pos) (hi : pos < b) : cell row pos = false := by
    let offset := i + 20 - pos
    have fit : offset < 21 := by dsimp [offset]; omega
    have shift : w + 2 ≤ offset := by dsimp [offset]; omega
    have size : word < 2 ^ (w + 2) := by rcases shape with rfl | rfl <;> decide
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) shift
    have small : word < 2 ^ offset := Nat.lt_of_lt_of_le size pow
    have h := digit offset fit
    rw [show i + 20 - offset = pos by dsimp [offset]; omega, Nat.div_eq_of_lt small] at h
    cases q : cell row pos <;> simp_all
  have bound := runLength_at_least (row := row) (a := b - 17) (b := b) (by omega) oldZeros atBoundary
  have last := oldZeros (b - 1) (by omega) (by omega)
  refine ⟨by omega, zeroRun_of_boundary (by omega) last atBoundary, ?_⟩
  have first := readWord_shift_to_end (cell row) i (21 - (8 + w)) (8 + w)
  rw [show 21 - (8 + w) + (8 + w) = 21 by omega, inputWord,
    show i + (21 - (8 + w)) = b - 6 by omega] at first
  have small : word < 2 ^ (8 + w) := by rcases shape with rfl | rfl <;> decide
  rw [Nat.mod_eq_of_lt small] at first
  have five := readWord_true (a := cell row) (i := i + 21) (len := 5) follows
  rw [show 13 + w = (8 + w) + 5 by omega, readWord_append, ← first,
    show b - 6 + (8 + w) = i + 21 by omega, five]
  rcases shape with rfl | rfl <;> rfl

theorem MovingOrbit.singletonStep_check (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    {catalog : HeightCatalog} {index : CatalogIndex}
    (trace : HeightTrace (catalog.graph mode.classes) orb mode maximum)
    (coverage : catalog.check mode.classes (outgoingCoverage mode.classes index) = true)
    (check : catalog.check mode.classes (scanFromEdges mode.classes index 5 singletonStart singletonPathCheck) = true)
    (t i : Nat) (singleton : orb.singletonAt mode maximum t i) :
    ((runLabel (orb.row t) i).word = 5 ∨ (runLabel (orb.row t) i).word = 13) ∧
      (∀ k < 5, cell (orb.row t) (i + 21 + k) = true) ∧ orb.singletonAt mode maximum (t + 1) (i + 5) := by
  let path := orb.path mode maximum t i 6
  have checked : singletonPathCheck path = true :=
    scanFromEdges_sound coverage check (trace t i) singleton (orb.path_walk trace t (i + 1) 5)
      (orb.path_length mode maximum t (i + 1) 5)
  unfold singletonPathCheck at checked
  rw [orb.path_at mode maximum t i 6 0 (by decide), orb.path_at mode maximum t i 6 5 (by decide)] at checked
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨shape, nextFive⟩ := Bool.and_eq_true_iff.mp a
  refine ⟨of_decide_eq_true shape, ?_, b⟩
  intro k hk
  have get := List.all_eq_true.mp nextFive k (List.mem_range.mpr hk)
  rw [orb.pathX_eq mode maximum t i 6 (k + 1) (by omega), show i + (k + 1) + 20 = i + 21 + k by omega] at get
  exact get

theorem MovingOrbit.singletonProgress (orb : MovingOrbit n) {t i : Nat} (late : n + 18 ≤ i)
    (shape : (runLabel (orb.row t) i).word = 5 ∨ (runLabel (orb.row t) i).word = 13)
    (follows : ∀ k < 5, cell (orb.row t) (i + 21 + k) = true)
    (newShape : (runLabel (orb.row (t + 1)) (i + 5)).word = 5 ∨
      (runLabel (orb.row (t + 1)) (i + 5)).word = 13) :
    StrictDrift (orb.packetMeasure t i) (orb.packetMeasure (t + 1) (i + 5)) := by
  let word := (runLabel (orb.row t) i).word
  let nextWord := (runLabel (orb.row (t + 1)) (i + 5)).word
  let w := packetWidth word
  let v := packetWidth nextWord
  let b := i + 20 - (w + 1)
  let length := runLength (orb.row t) (b - 1)
  obtain ⟨long, run, window⟩ := packet_from_window (row := orb.row t) late (word := word) rfl shape follows
  change 17 ≤ length at long
  change ZeroRun (orb.row t) (b - length) b at run
  have widths : w = 1 ∨ w = 2 := by dsimp [w, packetWidth]; split <;> simp_all
  have vWidths : v = 1 ∨ v = 2 := by dsimp [v, packetWidth]; split <;> simp_all
  have room : 6 ≤ b - length := by
    have h := hasRunLength_of_positive (row := orb.row t) (i := b - 1) (by omega : 0 < length)
    have bound : length ≤ n := h.bound
    dsimp [b]
    omega
  have output := moving_packet_word (row := orb.row t) (b := b) (by dsimp [b]; omega) widths window
  have compare : nextWord / 8 % 2 = (if w = 1 then 13 else 5) / 8 % 2 := by
    have original := readWord_bit (cell (orb.row (t + 1))) (i + 5) 21 3 (by decide)
    have packet := readWord_bit (cell (movingStep (orb.row t))) b (7 + w) 3 (by omega)
    rw [output, ← orb.next, show b + (7 + w - 1 - 3) = i + 5 + (21 - 1 - 3) by dsimp [b]; omega] at packet
    exact original.trans packet.symm
  have nextWidth : v = 3 - w := by
    have oldForm : word = 5 ∨ word = 13 := shape
    have newForm : nextWord = 5 ∨ nextWord = 13 := newShape
    change nextWord / 8 % 2 = (if packetWidth word = 1 then 13 else 5) / 8 % 2 at compare
    change packetWidth nextWord = 3 - packetWidth word
    rcases oldForm with old | old <;> rcases newForm with new | new <;>
      rw [old, new] at compare ⊢ <;> (try decide) <;> contradiction
  have growth := moving_packet_growth (row := orb.row t) (a := b - length) (b := b) run room
    (by have := run.1; omega) widths window
  have len : b - (b - length) = length := by have := run.1; omega
  rw [len, ← orb.next] at growth
  right
  refine ⟨rfl, ?_⟩
  change (length : Int) + (w : Int) < (runLength (orb.row (t + 1)) (i + 5 + 20 - (v + 1) - 1) : Int) + (v : Int)
  have aligned : i + 5 + 20 - (v + 1) - 1 = b + 2 * w + 1 := by dsimp [b]; omega
  rw [aligned]
  omega

theorem noSingleton_of_scan {orb : MovingOrbit n} {mode : HeightMode} {maximum : Int}
    {catalog : HeightCatalog} {index : CatalogIndex}
    (trace : HeightTrace (catalog.graph mode.classes) orb mode maximum) (odd : (n + 1) % 2 = 1)
    (coverage : catalog.check mode.classes (outgoingCoverage mode.classes index) = true)
    (check : catalog.check mode.classes (scanFromEdges mode.classes index 5 singletonStart singletonPathCheck) = true) :
    ∀ t i, ¬ orb.singletonAt mode maximum t i := by
  intro t i single
  let loc := i + (n + 18) * (2 * (n + 1))
  have late : n + 18 ≤ loc := by
    have h := Nat.mul_le_mul_left (n + 18) (show 1 ≤ 2 * (n + 1) by omega)
    simp only [Nat.mul_one] at h
    dsimp [loc]
    omega
  have atLoc : orb.singletonAt mode maximum t loc := by
    unfold MovingOrbit.singletonAt
    rw [(orb.heightVertex_spacePeriod odd mode maximum t).add_mul,
      (orb.heightLabel_spacePeriod odd mode maximum t).add_mul]
    exact single
  apply periodic_drift_impossible orb.packetMeasure
    (fun t i => n + 18 ≤ i ∧ orb.singletonAt mode maximum t i) orb.period (n + 1) orb.positive
    (Nat.zero_lt_succ n) orb.packetMeasure_timePeriod orb.packetMeasure_spacePeriod _ ⟨t, loc, late, atLoc⟩
  intro t i ⟨late, single⟩
  obtain ⟨shape, follows, successor⟩ := orb.singletonStep_check mode maximum trace coverage check t i single
  have next := orb.singletonStep_check mode maximum trace coverage check (t + 1) (i + 5) successor
  exact ⟨i + 5, ⟨by omega, successor⟩, orb.singletonProgress late shape follows next.1⟩

def singletonRemovalCheck (mode : HeightMode) (after : HeightCatalog) (p q : HeightVertex) (e : HeightLabel) : Bool :=
  singletonDeparture p.x e.xMarker || singletonDeparture p.y e.yMarker ||
    after.contains mode.classes (p, q, e)

theorem HeightTrace.removeSingletons {orb : MovingOrbit n} {mode : HeightMode} {maximum : Int}
    {before after : HeightCatalog} (trace : HeightTrace (before.graph mode.classes) orb mode maximum)
    (none : ∀ t i, ¬ orb.singletonAt mode maximum t i)
    (check : before.check mode.classes (singletonRemovalCheck mode after) = true) :
    HeightTrace (after.graph mode.classes) orb mode maximum := by
  intro t i
  have hx : singletonDeparture (orb.heightVertex mode maximum t i).x (orb.heightLabel mode maximum t i).xMarker = false :=
    Bool.eq_false_iff.mpr (none t i)
  have hy : singletonDeparture (orb.heightVertex mode maximum t i).y (orb.heightLabel mode maximum t i).yMarker = false :=
    Bool.eq_false_iff.mpr (none (t + 1) i)
  have checked := HeightCatalog.check_sound check (trace t i)
  apply HeightCatalog.contains_sound
  simpa only [singletonRemovalCheck, hx, hy, Bool.false_or] using checked

end RadiusThreeParity

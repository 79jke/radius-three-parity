import RadiusThreeParity.PathCertificate
import RadiusThreeParity.Packet

namespace RadiusThreeParity

def measuredDrift (data : DriftData) (p q : Nat × Nat) (low : Int) (high : Option Int) : Bool :=
  let a := data.level p
  let b := data.level q
  if a < b then true else if a = b then
    let scale := data.multiplier a
    if 0 ≤ scale then decide (1 ≤ scale * low + data.potential p - data.potential q)
    else match high with
      | none => false
      | some hi => decide (1 ≤ scale * hi + data.potential p - data.potential q)
  else false

theorem measuredDrift_sound {data : DriftData} {p q : Nat × Nat} {oldLen newLen : Nat}
    {low : Int} {high : Option Int} (ok : measuredDrift data p q low high = true)
    (lower : low ≤ (newLen : Int) - (oldLen : Int))
    (upper : ∀ hi, high = some hi → (newLen : Int) - (oldLen : Int) ≤ hi) :
    StrictDrift (data.score p oldLen) (data.score q newLen) := by
  apply data.increases
  by_cases ordered : data.level p < data.level q
  · exact Or.inl ordered
  by_cases same : data.level p = data.level q
  · right
    refine ⟨same, ?_⟩
    simp only [measuredDrift, if_neg ordered, if_pos same] at ok
    let scale := data.multiplier (data.level p)
    by_cases positive : 0 ≤ scale
    · rw [if_pos positive] at ok
      have h := Int.mul_le_mul_of_nonneg_left lower positive
      have checked := of_decide_eq_true ok
      change 1 ≤ scale * low + _ - _ at checked
      change 1 ≤ scale * ((newLen : Int) - (oldLen : Int)) + _ - _
      omega
    · rw [if_neg positive] at ok
      cases hi : high with
      | none => rw [hi] at ok; contradiction
      | some value =>
        rw [hi] at ok
        have h := Int.mul_le_mul_of_nonpos_left (show scale ≤ 0 by omega) (upper value hi)
        have checked := of_decide_eq_true ok
        change 1 ≤ scale * value + _ - _ at checked
        change 1 ≤ scale * ((newLen : Int) - (oldLen : Int)) + _ - _
        omega
  · simp [measuredDrift, ordered, same] at ok

def pathX (path : List HeightEdge) (i : Nat) : Bool :=
  ((path[i]?.map (fun e => e.2.2.word % 2 == 1)).getD false)

def pathY (path : List HeightEdge) (i : Nat) : Bool :=
  ((path[i]?.map (fun e => localRule (e.2.2.word % 128))).getD false)

def pathYDeparture (path : List HeightEdge) (i : Nat) : Bool :=
  ((path[i]?.map (fun e => departureBool e.1.y e.2.2.yMarker)).getD false)

def xDeparture (p : HeightVertex) (e : HeightLabel) : Bool := departureBool p.x e.xMarker

def singletonDeparture (p : HeightState) (marker : Nat) : Bool :=
  departureBool p marker && p.scanner == 1

def pathYDepartureOffset (path : List HeightEdge) : Nat :=
  1 + (List.range 7).findIdx (fun k => pathYDeparture path (k + 1))

def driftPathCheck (cert : DriftData) (path : List HeightEdge) : Bool :=
  let j := pathYDepartureOffset path
  match path[0]?, path[j]? with
  | some a, some b =>
    let old := visibleZeroRun 21 a.2.2.word
    let new := visibleZeroRun 15 (outputWord b.2.2.word 15)
    let p := (min old 10, readWord (pathX path) 1 4)
    let q := (min new 10, readWord (pathY path) (j + 1) 4)
    let precise := 2 * ((((j : Nat) : Int) - 3) / 2)
    let visible := (new : Int) - (old : Int)
    decide (j ≤ 7) && pathYDeparture path j &&
      (if 10 ≤ old then
        (List.range j).all (fun k => !pathY path k) && measuredDrift cert p q precise (some precise)
      else measuredDrift cert p q visible (if new < 14 then some visible else none))
  | _, _ => false

theorem MovingOrbit.pathX_eq (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    (t i len k : Nat) (fit : k < len) :
    pathX (orb.path mode maximum t i len) k = cell (orb.row t) (i + k + 20) := by
  unfold pathX
  rw [orb.path_at mode maximum t i len k fit]
  change (readWord (cell (orb.row t)) (i + k) 21 % 2 == 1) = _
  rw [readWord_last]
  cases cell (orb.row t) (i + k + 20) <;> rfl

theorem MovingOrbit.pathY_eq (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    (t i len k : Nat) (fit : k < len) :
    pathY (orb.path mode maximum t i len) k = cell (orb.row (t + 1)) (i + k + 20) := by
  unfold pathY
  rw [orb.path_at mode maximum t i len k fit]
  change localRule (readWord (cell (orb.row t)) (i + k) 21 % 128) = _
  have suffix : readWord (cell (orb.row t)) (i + k) 21 % 128 =
      readWord (cell (orb.row t)) (i + k + 14) 7 := readWord_shift_to_end _ _ 14 7
  rw [suffix, ← movingStep_fromLeft, orb.next]

theorem MovingOrbit.pathYDeparture_eq (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    (t i len k : Nat) (fit : k < len) : pathYDeparture (orb.path mode maximum t i len) k = true ↔
      orb.departs mode maximum (t + 1) (i + k) := by
  unfold pathYDeparture
  rw [orb.path_at mode maximum t i len k fit]
  change departureBool (orb.heightVertex mode maximum t (i + k)).y
    (orb.heightLabel mode maximum t (i + k)).yMarker = true ↔ _
  rw [departureBool_iff]
  exact orb.departs_next mode maximum t (i + k)

theorem MovingOrbit.markerRun (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    (upper : ∀ t i, orb.height t i ≤ maximum) (t i : Nat) (late : n ≤ i + 19)
    (dep : orb.departs mode maximum t i) :
    ZeroRun (orb.row t) (i + 20 - orb.departureLength t i) (i + 20) ∧
      orb.departureLength t i % 2 = 1 := by
  have marker := ((orb.departs_iff mode maximum upper t i).mp dep).2
  have h := endsOddZero_run (row := orb.row t) (b := i + 20) (by omega)
  exact h marker

theorem MovingOrbit.driftWalk_sound (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    (upper : ∀ t i, orb.height t i ≤ maximum) (cert : DriftData)
    (noJoin : ∀ t a b, ZeroRun (orb.row t) a b → 18 ≤ a → 10 ≤ b - a →
      cell (orb.row (t + 1)) (a + 3) = false → cell (orb.row (t + 1)) (a + 2) = true)
    (t i : Nat) (late : n + 18 ≤ i) (dep : orb.departs mode maximum t i)
    (checked : driftPathCheck cert (orb.path mode maximum t i 12) = true) :
    ∃ j, i < j ∧ orb.departs mode maximum (t + 1) j ∧
      StrictDrift (cert.score (orb.departureProfile t i) (orb.departureLength t i))
        (cert.score (orb.departureProfile (t + 1) j) (orb.departureLength (t + 1) j)) := by
  let path := orb.path mode maximum t i 12
  let j := pathYDepartureOffset path
  have hj : j < 12 := by
    have bound := List.findIdx_le_length (xs := List.range 7) (p := fun k => pathYDeparture path (k + 1))
    simp only [List.length_range] at bound
    change 1 + _ < 12
    omega
  have positive : 0 < j := by change 0 < 1 + _; omega
  have at0 := orb.path_at mode maximum t i 12 0 (by decide)
  have atJ := orb.path_at mode maximum t i 12 j hj
  change driftPathCheck cert path = true at checked
  unfold driftPathCheck at checked
  change (match path[0]?, path[j]? with | some a, some b => _ | _, _ => false) = true at checked
  rw [at0, atJ] at checked
  dsimp only at checked
  let old := visibleZeroRun 21 (orb.heightLabel mode maximum t i).word
  let new := visibleZeroRun 15 (outputWord (orb.heightLabel mode maximum t (i + j)).word 15)
  let p := (min old 10, readWord (pathX path) 1 4)
  let q := (min new 10, readWord (pathY path) (j + 1) 4)
  let precise : Int := 2 * ((((j : Nat) : Int) - 3) / 2)
  let visible : Int := (new : Int) - (old : Int)
  have parts : (decide (j ≤ 7) && pathYDeparture path j) = true ∧
      (if 10 ≤ old then (List.range j).all (fun k => !pathY path k) && measuredDrift cert p q precise (some precise)
        else measuredDrift cert p q visible (if new < 14 then some visible else none)) = true :=
    Bool.and_eq_true_iff.mp checked
  obtain ⟨bound, follows⟩ := Bool.and_eq_true_iff.mp parts.1
  have jBound : j ≤ 7 := of_decide_eq_true bound
  have desc := (orb.pathYDeparture_eq mode maximum t i 12 j hj).mp follows
  refine ⟨i + j, by omega, desc, ?_⟩
  let oldLen := orb.departureLength t i
  let newLen := orb.departureLength (t + 1) (i + j)
  obtain ⟨oldRun, oldOdd⟩ := orb.markerRun mode maximum upper t i (by omega) dep
  obtain ⟨newRun, newOdd⟩ := orb.markerRun mode maximum upper (t + 1) (i + j) (by omega) desc
  have oldAt : old = min oldLen 20 := by
    have h := visibleZeroRun_correct (width := 21) oldRun (by decide) (by omega)
    have oldFits : 0 < i + 20 - oldLen := oldRun.1
    have eq : i + 20 - (i + 20 - oldLen) = oldLen := by omega
    change visibleZeroRun 21 (readWord (cell (orb.row t)) (i + 20 + 1 - 21) 21) =
      min (i + 20 - (i + 20 - oldLen)) 20 at h
    rwa [show i + 20 + 1 - 21 = i by omega, eq] at h
  have newAt : new = min newLen 14 := by
    have h := visibleZeroRun_correct (width := 15) newRun (by decide) (by omega)
    have newFits : 0 < i + j + 20 - newLen := newRun.1
    have eq : i + j + 20 - (i + j + 20 - newLen) = newLen := by omega
    have wordEq : outputWord (orb.heightLabel mode maximum t (i + j)).word 15 =
        readWord (cell (orb.row (t + 1))) (i + j + 6) 15 := by
      change outputWord (readWord (cell (orb.row t)) (i + j) 21) 15 = _
      rw [outputWord_movingStep, orb.next]
    unfold new
    rw [wordEq]
    change visibleZeroRun 15 (readWord (cell (orb.row (t + 1))) (i + j + 20 + 1 - 15) 15) =
      min (i + j + 20 - (i + j + 20 - newLen)) 14 at h
    rwa [show i + j + 20 + 1 - 15 = i + j + 6 by omega, eq] at h
  have pEq : p = orb.departureProfile t i := by
    apply Prod.ext
    · change min old 10 = min oldLen 10
      rw [oldAt, Nat.min_assoc, show min 20 10 = 10 by decide]
    · apply readWord_eq_of_agree
      intro k hk
      rw [orb.pathX_eq mode maximum t i 12 (1 + k) (by omega), show i + (1 + k) + 20 = i + 21 + k by omega]
  have qEq : q = orb.departureProfile (t + 1) (i + j) := by
    apply Prod.ext
    · change min new 10 = min newLen 10
      rw [newAt, Nat.min_assoc, show min 14 10 = 10 by decide]
    · apply readWord_eq_of_agree
      intro k hk
      rw [orb.pathY_eq mode maximum t i 12 (j + 1 + k) (by omega), show i + (j + 1 + k) + 20 = i + j + 21 + k by omega]
  rw [← pEq, ← qEq]
  by_cases long : 10 ≤ old
  · have h := parts.2
    rw [if_pos long] at h
    obtain ⟨allZero, drift⟩ := Bool.and_eq_true_iff.mp h
    let a := i + 20 - oldLen
    have geLen : 10 ≤ oldLen := by omega
    have len : i + 20 - a = oldLen := by have := oldRun.1; dsimp [a]; omega
    have aRoom : 18 ≤ a := by
      have hr := hasRunLength_of_positive (row := orb.row t) (i := i + 19) (by exact Nat.zero_lt_of_lt geLen)
      have limit : oldLen ≤ n := hr.bound
      change 18 ≤ i + 20 - oldLen
      omega
    have yzero (pos : Nat) (lo : i + 20 ≤ pos) (hi : pos < i + 20 + j) : cell (movingStep (orb.row t)) pos = false := by
      let k := pos - (i + 20)
      have kj : k < j := by dsimp [k]; omega
      have z := List.all_eq_true.mp allZero k (List.mem_range.mpr kj)
      rw [orb.pathY_eq mode maximum t i 12 k (by omega), orb.next,
        show i + k + 20 = pos by dsimp [k]; omega] at z
      simpa using z
    have outOne : cell (movingStep (orb.row t)) (i + 20 + j) = true := by
      rw [← orb.next, show i + 20 + j = i + j + 20 by omega]
      exact newRun.2.2.2.1
    have delta := long_run_drift oldRun (by omega) (by omega)
      (by intro hzero; rw [← orb.next] at hzero ⊢; exact noJoin t a (i + 20) oldRun aRoom (by omega) hzero)
      yzero outOne (by rw [len]; exact oldOdd)
      (by rw [← orb.next, show i + 20 + j - 1 = i + j + 19 by omega]; exact newOdd)
    rw [← orb.next, show i + 20 + j - 1 = i + j + 19 by omega, len] at delta
    have exactDelta : (newLen : Int) - (oldLen : Int) = precise := delta
    exact measuredDrift_sound drift
      (by change precise ≤ (newLen : Int) - (oldLen : Int); rw [exactDelta]; exact Int.le_refl _)
      (fun hi he => by
        have eq : hi = precise := Option.some.inj he.symm
        change (newLen : Int) - (oldLen : Int) ≤ hi
        rw [eq, exactDelta]
        exact Int.le_refl _)
  · have drift := parts.2
    rw [if_neg long] at drift
    have oldExact : old = oldLen := by omega
    apply measuredDrift_sound drift
    · change (new : Int) - (old : Int) ≤ (newLen : Int) - (oldLen : Int)
      omega
    · intro hi he
      by_cases known : new < 14
      · rw [if_pos known] at he
        have eq := Option.some.inj he
        change (new : Int) - (old : Int) = hi at eq
        omega
      · rw [if_neg known] at he
        contradiction

def pathCenter (path : List HeightEdge) (i : Nat) : Bool :=
  ((path[i]?.map (fun e => e.2.2.word / 8 % 2 == 1)).getD false)

def plateauStart (_ : HeightVertex) (e : HeightLabel) : Bool :=
  (e.word / 8 % 2 == 1) && !localRule (e.word % 128)

def plateauCheck (path : List HeightEdge) : Bool :=
  !(List.range 4).all (fun k => !pathCenter path (k + 1) && !pathY path (k + 1))

theorem MovingOrbit.pathCenter_eq (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    (t i len k : Nat) (fit : k < len) :
    pathCenter (orb.path mode maximum t i len) k = cell (orb.row t) (i + k + 17) := by
  unfold pathCenter
  rw [orb.path_at mode maximum t i len k fit]
  change (readWord (cell (orb.row t)) (i + k) 21 / 8 % 2 == 1) = _
  have b := readWord_bit (cell (orb.row t)) (i + k) 21 3 (by decide)
  change readWord (cell (orb.row t)) (i + k) 21 / 8 % 2 = (cell (orb.row t) (i + k + 17)).toNat at b
  rw [b]
  cases cell (orb.row t) (i + k + 17) <;> rfl

theorem noJoin_of_scan {orb : MovingOrbit n} {mode : HeightMode} {maximum : Int}
    {catalog : HeightCatalog} {index : CatalogIndex}
    (trace : HeightTrace (catalog.graph mode.classes) orb mode maximum)
    (coverage : catalog.check mode.classes (outgoingCoverage mode.classes index) = true)
    (check : catalog.check mode.classes (scanFromEdges mode.classes index 4 plateauStart plateauCheck) = true) :
    ∀ t a b, ZeroRun (orb.row t) a b → 18 ≤ a → 10 ≤ b - a →
      cell (orb.row (t + 1)) (a + 3) = false → cell (orb.row (t + 1)) (a + 2) = true := by
  intro t a b run room long zero
  cases h : cell (orb.row (t + 1)) (a + 2) with
  | true => rfl
  | false =>
    let i := a - 18
    let path := orb.path mode maximum t i 5
    have atStart : plateauStart (orb.heightVertex mode maximum t i) (orb.heightLabel mode maximum t i) = true := by
      change (pathCenter path 0 && !pathY path 0) = true
      rw [orb.pathCenter_eq mode maximum t i 5 0 (by decide), orb.pathY_eq mode maximum t i 5 0 (by decide),
        show i + 0 + 17 = a - 1 by dsimp [i]; omega, show i + 0 + 20 = a + 2 by dsimp [i]; omega, run.2.2.1, h]
      rfl
    have checked : plateauCheck path = true := scanFromEdges_sound coverage check (trace t i) atStart
      (orb.path_walk trace t (i + 1) 4) (orb.path_length mode maximum t (i + 1) 4)
    have allZero : (List.range 4).all (fun k => !pathCenter path (k + 1) && !pathY path (k + 1)) = true := by
      apply List.all_eq_true.mpr
      intro k hk
      have fit := List.mem_range.mp hk
      rw [orb.pathCenter_eq mode maximum t i 5 (k + 1) (by omega),
        orb.pathY_eq mode maximum t i 5 (k + 1) (by omega),
        show i + (k + 1) + 17 = a + k by dsimp [i]; omega,
        show i + (k + 1) + 20 = a + 3 + k by dsimp [i]; omega,
        run.2.2.2.2 (a + k) (by omega) (by omega)]
      have after : cell (orb.row (t + 1)) (a + 3 + k) = false := by
        by_cases atZero : k = 0
        · simpa [atZero] using zero
        · rw [orb.next]
          exact movingStep_zero_left run (by omega) (by omega) _ (by omega) (by omega)
      rw [after]
      rfl
    simp only [plateauCheck, allZero, Bool.not_true, Bool.false_eq_true] at checked

theorem noDepartures_of_scan {orb : MovingOrbit n} {mode : HeightMode} {maximum : Int}
    {catalog : HeightCatalog} {index : CatalogIndex}
    (trace : HeightTrace (catalog.graph mode.classes) orb mode maximum)
    (odd : (n + 1) % 2 = 1) (upper : ∀ t i, orb.height t i ≤ maximum) (cert : DriftData)
    (coverage : catalog.check mode.classes (outgoingCoverage mode.classes index) = true)
    (plateau : catalog.check mode.classes (scanFromEdges mode.classes index 4 plateauStart plateauCheck) = true)
    (checked : catalog.check mode.classes (scanFromEdges mode.classes index 11 xDeparture (driftPathCheck cert)) = true) :
    ¬ ∃ t i, orb.departs mode maximum t i := by
  apply orb.noDeparture_of_drift mode maximum cert
  intro t i dep
  let i' := i + (n + 18) * (2 * (n + 1))
  have late : n + 18 ≤ i' := by
    have h := Nat.mul_le_mul_left (n + 18) (show 1 ≤ 2 * (n + 1) by omega)
    simp only [Nat.mul_one] at h
    dsimp [i']
    omega
  have d' : orb.departs mode maximum t i' := by
    unfold MovingOrbit.departs
    rw [(orb.heightVertex_spacePeriod odd mode maximum t).add_mul,
      (orb.heightLabel_spacePeriod odd mode maximum t).add_mul]
    exact dep
  have passed : driftPathCheck cert (orb.path mode maximum t i' 12) = true :=
    scanFromEdges_sound coverage checked (trace t i') (departureBool_iff.mpr d')
      (orb.path_walk trace t (i' + 1) 11) (orb.path_length mode maximum t (i' + 1) 11)
  obtain ⟨j, _, subsequent, strict⟩ :=
    orb.driftWalk_sound mode maximum upper cert (noJoin_of_scan trace coverage plateau) t i' late d' passed
  have ix : i' = i + ((n + 18) * 2) * (n + 1) := by dsimp [i']; ac_rfl
  rw [ix, (orb.departureLength_spacePeriod t).add_mul, (orb.departureProfile_spacePeriod t).add_mul] at strict
  exact ⟨j, subsequent, strict⟩

end RadiusThreeParity

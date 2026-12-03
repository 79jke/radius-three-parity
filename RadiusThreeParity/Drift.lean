import RadiusThreeParity.HeightLayer

namespace RadiusThreeParity

def StrictDrift (a b : Nat × Int) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem StrictDrift.trans {a b c : Nat × Int} (ab : StrictDrift a b) (bc : StrictDrift b c) :
    StrictDrift a c := by
  rcases ab with jump | ⟨same, inc⟩ <;> rcases bc with jump' | ⟨same', inc'⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨same.trans same', by omega⟩

theorem StrictDrift.irrefl (a : Nat × Int) : ¬ StrictDrift a a := by
  unfold StrictDrift
  intro h
  rcases h with jump | ⟨_, increase⟩ <;> omega

/-- A strictly increasing sequence under the drift order cannot have finite image. -/
theorem finite_drift_impossible (measure : Nat → Nat × Int) (values : List (Nat × Int))
    (covers : ∀ i, measure i ∈ values) (strict : ∀ i, StrictDrift (measure i) (measure (i + 1))) : False := by
  obtain ⟨s, t, less, eq⟩ := repeat_of_finite values measure covers
  have it (d : Nat) : StrictDrift (measure s) (measure (s + d + 1)) := by
    induction d with
    | zero => exact strict s
    | succ d ih => exact ih.trans (strict (s + d + 1))
  have h := it (t - s - 1)
  rw [show s + (t - s - 1) + 1 = t by omega, ← eq] at h
  exact StrictDrift.irrefl _ h

/-- Successive descendants with strict drift contradict spatial and temporal periodicity. -/
theorem periodic_drift_impossible (measure : Nat → Nat → Nat × Int) (dep : Nat → Nat → Prop)
    (timePeriod spacePeriod : Nat) (timePos : 0 < timePeriod) (spacePos : 0 < spacePeriod)
    (timeRepeats : ∀ i, SeqPeriod (fun t => measure t i) timePeriod)
    (spaceRepeats : ∀ t, SeqPeriod (measure t) spacePeriod)
    (descendant : ∀ t i, dep t i → ∃ j, dep (t + 1) j ∧ StrictDrift (measure t i) (measure (t + 1) j))
    (start : ∃ t i, dep t i) : False := by
  classical
  obtain ⟨t, i, present⟩ := start
  let State := { ti : Nat × Nat // dep ti.1 ti.2 }
  let score (a : State) := measure a.val.1 a.val.2
  let witness (a : State) := descendant a.val.1 a.val.2 a.property
  let next (a : State) : State :=
    ⟨(a.val.1 + 1, Classical.choose (witness a)), (Classical.choose_spec (witness a)).1⟩
  let orbit k := evolve next (⟨(t, i), present⟩ : State) k
  let values := (List.range timePeriod).flatMap fun r => (List.range spacePeriod).map (measure r)
  apply finite_drift_impossible (fun k => score (orbit k)) values
  · intro k
    let a := orbit k
    apply List.mem_flatMap.mpr
    refine ⟨a.val.1 % timePeriod, List.mem_range.mpr (Nat.mod_lt _ timePos), ?_⟩
    apply List.mem_map.mpr
    refine ⟨a.val.2 % spacePeriod, List.mem_range.mpr (Nat.mod_lt _ spacePos), ?_⟩
    change measure (a.val.1 % timePeriod) (a.val.2 % spacePeriod) = measure a.val.1 a.val.2
    have eq1 := (timeRepeats (a.val.2 % spacePeriod)).mod a.val.1
    exact eq1.trans ((spaceRepeats a.val.1).mod a.val.2)
  · intro k
    exact (Classical.choose_spec (witness (orbit k))).2

def departure (state : HeightState) (marker : Nat) : Prop := state.deficit = 0 ∧ marker = 2

theorem departure_of_marker (mode : HeightMode) {range d next : Int} {marker : Bool}
    (nonneg : 0 ≤ d) :
    (mode.classOf range d = 0 ∧ heightMarker marker (mode.classOf range d) (mode.classOf range next) = 2) ↔
      d = 0 ∧ marker = true := by
  rw [mode.classOf_zero nonneg]
  constructor
  · intro ⟨zero, h⟩
    have cls := (mode.classOf_zero (range := range) nonneg).2 zero
    cases marker <;> simp_all [heightMarker]
  · intro ⟨zero, h⟩
    have cls := (mode.classOf_zero (range := range) nonneg).2 zero
    exact ⟨zero, by simp [heightMarker, h, cls]⟩

def MovingOrbit.departs (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int) (t i : Nat) : Prop :=
  departure (orb.heightVertex mode maximum t i).x (orb.heightLabel mode maximum t i).xMarker

theorem MovingOrbit.departs_iff (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    (upper : ∀ t i, orb.height t i ≤ maximum) (t i : Nat) :
    orb.departs mode maximum t i ↔ orb.deficit maximum t i = 0 ∧ (runLabel (orb.row t) i).xMarker = true := by
  have nonneg : 0 ≤ orb.deficit maximum t i := by
    have := upper t i
    unfold MovingOrbit.deficit
    omega
  exact departure_of_marker mode nonneg

theorem MovingOrbit.departs_next (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int) (t i : Nat) :
    departure (orb.heightVertex mode maximum t i).y (orb.heightLabel mode maximum t i).yMarker ↔
      orb.departs mode maximum (t + 1) i := Iff.rfl

noncomputable def MovingOrbit.departureLength (orb : MovingOrbit n) (t i : Nat) : Nat :=
  runLength (orb.row t) (i + 19)

/-- The finite profile stores the truncated zero-run length and four following bits. -/
noncomputable def MovingOrbit.departureProfile (orb : MovingOrbit n) (t i : Nat) : Nat × Nat :=
  (min (orb.departureLength t i) 10, readWord (cell (orb.row t)) (i + 21) 4)

theorem MovingOrbit.departureLength_spacePeriod (orb : MovingOrbit n) (t : Nat) :
    SeqPeriod (orb.departureLength t) (n + 1) := by
  intro i
  unfold MovingOrbit.departureLength
  rw [Nat.add_right_comm i (n + 1) 19, runLength_period]

theorem MovingOrbit.departureProfile_spacePeriod (orb : MovingOrbit n) (t : Nat) :
    SeqPeriod (orb.departureProfile t) (n + 1) := by
  intro i
  have shift : readWord (cell (orb.row t)) (i + (n + 1) + 21) 4 =
      readWord (cell (orb.row t)) (i + 21) 4 := by
    rw [Nat.add_right_comm i (n + 1) 21]
    exact seqPeriod_readWord (seqPeriod_cell (orb.row t)) 4 _
  unfold MovingOrbit.departureProfile
  rw [orb.departureLength_spacePeriod t i, shift]

/-- Each profile component has its own direction, scale, and vertex potential. -/
structure DriftData where
  level : Nat × Nat → Nat
  multiplier : Nat → Int
  potential : Nat × Nat → Int

def DriftData.score (cert : DriftData) (p : Nat × Nat) (length : Nat) : Nat × Int :=
  (cert.level p, cert.multiplier (cert.level p) * Int.ofNat length - cert.potential p)

theorem DriftData.increases (cert : DriftData) (p q : Nat × Nat) (oldLen newLen : Nat)
    (checked : cert.level p < cert.level q ∨
      (cert.level p = cert.level q ∧
        1 ≤ cert.multiplier (cert.level p) * (Int.ofNat newLen - Int.ofNat oldLen) +
          cert.potential p - cert.potential q)) :
    StrictDrift (cert.score p oldLen) (cert.score q newLen) := by
  change _ ∨ (_ = _ ∧ _ < _)
  rcases checked with bigger | ⟨same, inc⟩
  · exact Or.inl bigger
  · right
    refine ⟨same, ?_⟩
    simp only [DriftData.score, ← same]
    rw [Int.mul_sub] at inc
    omega

/-- A bounded periodic height profile cannot support the certified departure drift. -/
theorem MovingOrbit.noDeparture_of_drift (orb : MovingOrbit n) (mode : HeightMode) (maximum : Int)
    (cert : DriftData)
    (continuation : ∀ t i, orb.departs mode maximum t i →
      ∃ j, orb.departs mode maximum (t + 1) j ∧
        StrictDrift (cert.score (orb.departureProfile t i) (orb.departureLength t i))
          (cert.score (orb.departureProfile (t + 1) j) (orb.departureLength (t + 1) j))) :
    ¬ ∃ t i, orb.departs mode maximum t i := by
  let score t i := cert.score (orb.departureProfile t i) (orb.departureLength t i)
  intro start
  apply periodic_drift_impossible score (orb.departs mode maximum) orb.period (n + 1) orb.positive
    (Nat.zero_lt_succ n) _ _ continuation start
  · intro i t
    have h := orb.timePeriod t
    simp only [score, MovingOrbit.departureProfile, MovingOrbit.departureLength, h]
  · intro t i
    have hp := orb.departureProfile_spacePeriod t i
    have hl := orb.departureLength_spacePeriod t i
    dsimp only [score]
    rw [hp, hl]

end RadiusThreeParity

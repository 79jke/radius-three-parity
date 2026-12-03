import RadiusThreeParity.Height
import RadiusThreeParity.RunLayer

namespace RadiusThreeParity

/-- A time-periodic trajectory in the moving frame. -/
structure MovingOrbit (n : Nat) where
  start : Row n
  period : Nat
  positive : 0 < period
  returns : evolve movingStep start period = start

def MovingOrbit.row (orb : MovingOrbit n) (t : Nat) : Row n := evolve movingStep orb.start t

theorem MovingOrbit.next (orb : MovingOrbit n) (t : Nat) : orb.row (t + 1) = movingStep (orb.row t) := rfl

theorem MovingOrbit.timePeriod (orb : MovingOrbit n) : SeqPeriod orb.row orb.period := by
  intro t
  unfold MovingOrbit.row
  rw [Nat.add_comm, evolve_add, orb.returns]

theorem MovingOrbit.recurrent (orb : MovingOrbit n) (t : Nat) : Recurrent movingStep (orb.row t) :=
  recurrent_evolve ⟨orb.period, orb.positive, orb.returns⟩ t

theorem movingStep_uniform (n : Nat) (bit : Bool) : movingStep (uniform n bit) = uniform n bit := by
  rw [movingStep, step_uniform]
  rfl

theorem evolve_fixed {f : α → α} {a : α} (h : f a = a) (t : Nat) : evolve f a t = a := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [evolve, ih] using h

theorem MovingOrbit.mixed (orb : MovingOrbit n) (mixed : ∀ bit, orb.start ≠ uniform n bit) (t : Nat) :
    ∀ bit, orb.row t ≠ uniform n bit := by
  intro bit uniformAt
  have tBound : t ≤ t * orb.period := by
    have h := Nat.mul_le_mul_left t (show 1 ≤ orb.period from orb.positive)
    simpa only [Nat.mul_one] using h
  have returns := evolve_mul_period orb.returns t
  rw [← Nat.add_sub_of_le tBound, evolve_add] at returns
  change evolve movingStep (orb.row t) (t * orb.period - t) = orb.start at returns
  rw [uniformAt, evolve_fixed (movingStep_uniform n bit)] at returns
  exact mixed bit returns.symm

noncomputable def MovingOrbit.height (orb : MovingOrbit n) (t i : Nat) : Int :=
  centeredHeight (chargeRow (orb.row t)) (n + 1) i

noncomputable def MovingOrbit.center (orb : MovingOrbit n) (t : Nat) : Int :=
  rawHeight (chargeRow (orb.row t)) (n + 1) % 2

theorem MovingOrbit.center_constant (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1)
    (current : RunVertex → Int)
    (law : ∀ t i, current (runVertex (orb.row t) i) + current (runVertex (orb.row t) (i + 1)) =
      chargeRow (orb.row t) i - chargeRow (orb.row (t + 1)) i) (t : Nat) :
    orb.center t = orb.center 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (height_center_parity (law t) ((runVertex_period (orb.row t)).comp current) odd).symm.trans ih

theorem MovingOrbit.height_spacePeriod (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1) (t : Nat) :
    SeqPeriod (orb.height t) (2 * (n + 1)) :=
  centeredHeight_double_period (chargeRow_period (orb.row t)) odd

theorem MovingOrbit.height_timePeriod (orb : MovingOrbit n) (i : Nat) :
    SeqPeriod (fun t => orb.height t i) orb.period :=
  orb.timePeriod.comp fun row => centeredHeight (chargeRow row) (n + 1) i

theorem MovingOrbit.height_reflect (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1) (t i : Nat) :
    orb.height t (i + (n + 1)) = orb.center t - orb.height t i :=
  centeredHeight_reflect (chargeRow_period (orb.row t)) odd i

theorem MovingOrbit.height_current (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1)
    (current : RunVertex → Int)
    (law : ∀ t i, current (runVertex (orb.row t) i) + current (runVertex (orb.row t) (i + 1)) =
      chargeRow (orb.row t) i - chargeRow (orb.row (t + 1)) i) (t i : Nat) :
    orb.height (t + 1) i = orb.height t i + phase i (current (runVertex (orb.row t) i)) :=
  centeredHeight_current (law t) ((runVertex_period (orb.row t)).comp current) odd i

theorem MovingOrbit.height_spaceStep (orb : MovingOrbit n) (t i : Nat) :
    orb.height t (i + 1) = orb.height t i + phase i (chargeRow (orb.row t) i) :=
  centeredHeight_step _ _ _

private theorem max_interval (a : Nat → Int) (last : Nat) :
    ∃ i ≤ last, ∀ j ≤ last, a j ≤ a i := by
  induction last with
  | zero =>
    refine ⟨0, Nat.le_refl 0, fun j hj => ?_⟩
    have h : j = 0 := by omega
    rw [h]
    exact Int.le_refl _
  | succ last ih =>
    obtain ⟨i, hi, maximal⟩ := ih
    by_cases below : a (last + 1) ≤ a i
    · refine ⟨i, by omega, fun j hj => ?_⟩
      by_cases lastEq : j = last + 1
      · rwa [lastEq]
      · exact maximal j (by omega)
    · refine ⟨last + 1, by omega, fun j hj => ?_⟩
      by_cases lastEq : j = last + 1
      · rw [lastEq]
        exact Int.le_refl _
      · exact Int.le_trans (maximal j (by omega)) (by omega)

private theorem max_rectangle (a : Nat → Nat → Int) (lastT lastX : Nat) :
    ∃ t ≤ lastT, ∃ i ≤ lastX, ∀ u ≤ lastT, ∀ j ≤ lastX, a u j ≤ a t i := by
  classical
  let x u := Classical.choose (max_interval (a u) lastX)
  have hx u : x u ≤ lastX ∧ ∀ j ≤ lastX, a u j ≤ a u (x u) :=
    Classical.choose_spec (max_interval (a u) lastX)
  obtain ⟨t, ht, hmax⟩ := max_interval (fun u => a u (x u)) lastT
  exact ⟨t, ht, x t, (hx t).1, fun u hu j hj => Int.le_trans ((hx u).2 j hj) (hmax u hu)⟩

/-- A maximum is attained over time and on the spatial double cover. -/
theorem MovingOrbit.exists_maximum (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1) :
    ∃ t i, ∀ u j, orb.height u j ≤ orb.height t i := by
  obtain ⟨t, _, i, _, h⟩ := max_rectangle orb.height (orb.period - 1) (2 * (n + 1) - 1)
  refine ⟨t, i, fun u j => ?_⟩
  have ut := Nat.mod_lt u orb.positive
  have jx := Nat.mod_lt j (show 0 < 2 * (n + 1) by omega)
  have b := h (u % orb.period) (by omega) (j % (2 * (n + 1))) (by omega)
  have ht : orb.height (u % orb.period) (j % (2 * (n + 1))) = orb.height u (j % (2 * (n + 1))) :=
    (orb.height_timePeriod _).mod u
  rw [ht, (orb.height_spacePeriod odd u).mod j] at b
  exact b

noncomputable def MovingOrbit.deficit (orb : MovingOrbit n) (maximum : Int) (t i : Nat) : Int :=
  maximum - orb.height t i

theorem MovingOrbit.deficit_bounds (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1)
    (center : ∀ t, orb.center t = orb.center 0) (maximum : Int)
    (upper : ∀ t i, orb.height t i ≤ maximum) (t i : Nat) :
    0 ≤ orb.deficit maximum t i ∧ orb.deficit maximum t i ≤ 2 * maximum - orb.center 0 := by
  have h := upper t i
  have atReflect := upper t (i + (n + 1))
  rw [orb.height_reflect odd, center t] at atReflect
  unfold MovingOrbit.deficit
  omega

theorem MovingOrbit.deficit_reflect (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1)
    (center : ∀ t, orb.center t = orb.center 0) (maximum : Int) (t i : Nat) :
    orb.deficit maximum t (i + (n + 1)) = 2 * maximum - orb.center 0 - orb.deficit maximum t i := by
  unfold MovingOrbit.deficit
  rw [orb.height_reflect odd, center t]
  omega

theorem MovingOrbit.deficit_period (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1) (maximum : Int) (t : Nat) :
    SeqPeriod (orb.deficit maximum t) (2 * (n + 1)) :=
  (orb.height_spacePeriod odd t).comp (maximum - ·)

theorem MovingOrbit.deficit_current (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1)
    (current : RunVertex → Int)
    (law : ∀ t i, current (runVertex (orb.row t) i) + current (runVertex (orb.row t) (i + 1)) =
      chargeRow (orb.row t) i - chargeRow (orb.row (t + 1)) i) (maximum : Int) (t i : Nat) :
    orb.deficit maximum (t + 1) i = orb.deficit maximum t i - phase i (current (runVertex (orb.row t) i)) := by
  unfold MovingOrbit.deficit
  rw [orb.height_current odd current law]
  omega

theorem MovingOrbit.deficit_spaceStep (orb : MovingOrbit n) (maximum : Int) (t i : Nat) :
    orb.deficit maximum t (i + 1) = orb.deficit maximum t i - phase i (chargeRow (orb.row t) i) := by
  unfold MovingOrbit.deficit
  rw [orb.height_spaceStep]
  omega

theorem markerCharge_nonzero {present : Bool} (hp : present = true) (word : Nat) : markerCharge present word ≠ 0 := by
  simp only [hp, markerCharge, if_true, markerSign]
  split <;> omega

theorem phase_ne_zero (i : Nat) {z : Int} (h : z ≠ 0) : phase i z ≠ 0 := by
  unfold phase
  split <;> omega

theorem MovingOrbit.exists_departure (orb : MovingOrbit n) (odd : (n + 1) % 2 = 1)
    (maximum : Int) (upper : ∀ t i, orb.height t i ≤ maximum)
    (time start : Nat) (attains : orb.height time start = maximum)
    (someMarker : ∃ i, (runLabel (orb.row time) i).xMarker = true) :
    ∃ i, orb.deficit maximum time i = 0 ∧
      0 < orb.deficit maximum time (i + 1) ∧ (runLabel (orb.row time) i).xMarker = true := by
  apply Classical.byContradiction
  intro no
  have advance i (zero : orb.deficit maximum time i = 0) : orb.deficit maximum time (i + 1) = 0 := by
    have nonneg : 0 ≤ orb.deficit maximum time (i + 1) := by
      have h := upper time (i + 1)
      unfold MovingOrbit.deficit
      omega
    have transfer := orb.deficit_spaceStep maximum time i
    by_cases h : (runLabel (orb.row time) i).xMarker = true
    · exact Int.le_antisymm (Int.le_of_not_gt (fun p => no ⟨i, zero, p, h⟩)) nonneg
    · have noMarker : (runLabel (orb.row time) i).xMarker = false := Bool.eq_false_iff.mpr h
      have charge : chargeRow (orb.row time) i = 0 := by
        change markerCharge (runLabel (orb.row time) i).xMarker _ = 0
        simp [noMarker, markerCharge]
      rw [zero, charge] at transfer
      unfold phase at transfer
      split at transfer <;> omega
  have after (k : Nat) : orb.deficit maximum time (start + k) = 0 := by
    induction k with
    | zero => simp [MovingOrbit.deficit, attains]
    | succ k ih => exact advance (start + k) ih
  obtain ⟨i, yes⟩ := someMarker
  let j := i + start * (2 * (n + 1))
  have hstart : start ≤ j := by
    have h := Nat.mul_le_mul_left start (show 1 ≤ 2 * (n + 1) by omega)
    dsimp [j]
    omega
  have yesJ : (runLabel (orb.row time) j).xMarker = true := by
    have hl := (runLabel_period (orb.row time)).add_mul i (start * 2)
    rw [Nat.mul_assoc] at hl
    exact congrArg RunLabel.xMarker hl |>.trans yes
  have z := after (j - start)
  rw [Nat.add_sub_of_le hstart] at z
  have nonzero : chargeRow (orb.row time) j ≠ 0 :=
    markerCharge_nonzero yesJ _
  have transfer := orb.deficit_spaceStep maximum time j
  have sz := phase_ne_zero j nonzero
  rw [z, advance j z] at transfer
  omega

end RadiusThreeParity

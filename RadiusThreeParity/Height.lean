import RadiusThreeParity.GraphTrace

namespace RadiusThreeParity

/-- Apply the alternating spatial sign to a charge. -/
def phase (i : Nat) (x : Int) : Int := if i % 2 = 0 then x else -x

@[simp] theorem phase_zero (x : Int) : phase 0 x = x := rfl

theorem phase_add (i : Nat) (x y : Int) : phase i (x + y) = phase i x + phase i y := by
  unfold phase
  split <;> omega

theorem phase_sub (i : Nat) (x y : Int) : phase i (x - y) = phase i x - phase i y := by
  unfold phase
  split <;> omega

theorem phase_shift (i k : Nat) (odd : k % 2 = 1) (x : Int) : phase (i + k) x = -phase i x := by
  unfold phase
  by_cases even : i % 2 = 0
  · have h : (i + k) % 2 ≠ 0 := by omega
    simp [even, h]
  · have h : (i + k) % 2 = 0 := by omega
    simp [even, h]

theorem phase_succ (i : Nat) (x : Int) : phase (i + 1) x = -phase i x :=
  phase_shift i 1 (by decide) x

/-- Cumulative signed charge starting at the first site of the row. -/
def rawHeight (charge : Nat → Int) (i : Nat) : Int := sumPrefix (fun j => phase j (charge j)) i

/-- Center the height, rounding the origin down to an integer. -/
def centeredHeight (charge : Nat → Int) (width i : Nat) : Int :=
  rawHeight charge i - rawHeight charge width / 2

theorem rawHeight_shift {charge : Nat → Int} (period : SeqPeriod charge width)
    (odd : width % 2 = 1) (i : Nat) : rawHeight charge (i + width) =
      rawHeight charge width - rawHeight charge i := by
  unfold rawHeight
  rw [Nat.add_comm i width, sumPrefix_add_length]
  have shift j : phase (width + j) (charge (width + j)) = -phase j (charge j) := by
    rw [Nat.add_comm width j, period j, phase_shift j width odd]
  rw [sumPrefix_congr (fun j _ => shift j), sumPrefix_neg]
  omega

theorem centeredHeight_reflect {charge : Nat → Int} (period : SeqPeriod charge width)
    (odd : width % 2 = 1) (i : Nat) : centeredHeight charge width (i + width) =
      rawHeight charge width % 2 - centeredHeight charge width i := by
  unfold centeredHeight
  rw [rawHeight_shift period odd]
  omega

theorem centeredHeight_double_period {charge : Nat → Int} (period : SeqPeriod charge width)
    (odd : width % 2 = 1) : SeqPeriod (centeredHeight charge width) (2 * width) := by
  intro i
  rw [show i + 2 * width = i + width + width by omega,
    centeredHeight_reflect period odd, centeredHeight_reflect period odd]
  omega

theorem centeredHeight_step (charge : Nat → Int) (width i : Nat) :
    centeredHeight charge width (i + 1) = centeredHeight charge width i + phase i (charge i) := by
  unfold centeredHeight rawHeight
  rw [sumPrefix]
  omega

/-- The paired-row current identity turns the charge difference into a telescoping sum. -/
theorem rawHeight_current {a b current : Nat → Int}
    (currentLaw : ∀ i, current i + current (i + 1) = a i - b i) (k : Nat) :
    rawHeight a k - rawHeight b k = current 0 - phase k (current k) := by
  induction k with
  | zero => simp [rawHeight, sumPrefix]
  | succ k ih =>
    change sumPrefix (fun i => phase i (a i)) k + phase k (a k) -
      (sumPrefix (fun i => phase i (b i)) k + phase k (b k)) = _
    have h := congrArg (phase k) (currentLaw k)
    rw [phase_add, phase_sub] at h
    rw [phase_succ]
    unfold rawHeight at ih
    omega

theorem rawHeight_current_period {a b current : Nat → Int}
    (currentLaw : ∀ i, current i + current (i + 1) = a i - b i)
    (period : SeqPeriod current width) (odd : width % 2 = 1) :
    rawHeight a width - rawHeight b width = 2 * current 0 := by
  have h := rawHeight_current currentLaw width
  have hc : current width = current 0 := by simpa only [Nat.zero_add] using period 0
  have sign : phase width (current 0) = -current 0 := by simp [phase, show width % 2 ≠ 0 by omega]
  rw [hc, sign] at h
  omega

/-- The centered height changes by the signed current at the cut. -/
theorem centeredHeight_current {a b current : Nat → Int}
    (currentLaw : ∀ i, current i + current (i + 1) = a i - b i)
    (period : SeqPeriod current width) (odd : width % 2 = 1) (i : Nat) :
    centeredHeight b width i = centeredHeight a width i + phase i (current i) := by
  have h := rawHeight_current currentLaw i
  have hwidth := rawHeight_current_period currentLaw period odd
  unfold centeredHeight
  omega

theorem height_center_parity {a b current : Nat → Int}
    (currentLaw : ∀ i, current i + current (i + 1) = a i - b i)
    (period : SeqPeriod current width) (odd : width % 2 = 1) :
    rawHeight a width % 2 = rawHeight b width % 2 := by
  have hwidth := rawHeight_current_period currentLaw period odd
  omega

/-- Collapse an integer deficit to the bottom, interior, or top class. -/
def saturatedClass (range deficit : Int) : Nat :=
  if deficit = 0 then 0 else if deficit = range then 2 else 1

/-- Any local group of deficits of diameter at most three fits in range nine.
    The translation preserves differences and both endpoint tests. -/
theorem saturate_height {α : Type} [Nonempty α] (z : α → Int) (range : Int)
    (large : 4 ≤ range) (bounds : ∀ i, 0 ≤ z i ∧ z i ≤ range)
    (diameter : ∀ i j, z i - z j ≤ 3) :
    ∃ offset : Int, ∀ i,
      0 ≤ z i + offset ∧ z i + offset ≤ 9 ∧
      saturatedClass range (z i) = saturatedClass 9 (z i + offset) := by
  classical
  by_cases low : ∃ i, z i = 0
  · obtain ⟨j, hj⟩ := low
    refine ⟨0, fun i => ?_⟩
    have bound := bounds i
    have diam := diameter i j
    have notHigh : z i ≠ range := by omega
    have notHigh' : z i ≠ 9 := by omega
    exact ⟨by omega, by omega, by simp [saturatedClass, notHigh, notHigh']⟩
  by_cases high : ∃ i, z i = range
  · obtain ⟨j, hj⟩ := high
    refine ⟨9 - range, fun i => ?_⟩
    have bound := bounds i
    have diam := diameter j i
    have notLow : z i ≠ 0 := fun hz => low ⟨i, hz⟩
    have notLow' : z i + (9 - range) ≠ 0 := by omega
    have highIff : z i + (9 - range) = 9 ↔ z i = range := by omega
    exact ⟨by omega, by omega, by simp [saturatedClass, notLow, notLow', highIff]⟩
  · let j : α := Classical.choice ‹Nonempty α›
    refine ⟨4 - z j, fun i => ?_⟩
    have left := diameter j i
    have right := diameter i j
    have notLow : z i ≠ 0 := fun hz => low ⟨i, hz⟩
    have notHigh : z i ≠ range := fun hz => high ⟨i, hz⟩
    have notLow' : z i + (4 - z j) ≠ 0 := by omega
    have notHigh' : z i + (4 - z j) ≠ 9 := by omega
    exact ⟨by omega, by omega, by simp [saturatedClass, notLow, notHigh, notLow', notHigh']⟩

end RadiusThreeParity

import RadiusThreeParity.Drift

namespace RadiusThreeParity

theorem backCell_before {row : Row n} {i k : Nat} (h : k ≤ i) :
    backCell row i k = cell row (i - k) := by
  unfold backCell
  rw [show i + k * n = (i - k) + k * (n + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
    cell_add_periods]

theorem hasRunLength_of_positive {row : Row n} {i : Nat} (h : 0 < runLength row i) :
    HasRunLength row i (runLength row i) := by
  classical
  unfold runLength at h ⊢
  split at h
  · rename_i present
    simpa only [dif_pos present] using Classical.choose_spec present
  · omega

/-- A zero run with both ends specified, with the first following one at `b`. -/
def ZeroRun (row : Row n) (a b : Nat) : Prop :=
  0 < a ∧ a < b ∧ cell row (a - 1) = true ∧ cell row b = true ∧
    ∀ i, a ≤ i → i < b → cell row i = false

theorem ZeroRun.length {row : Row n} {a b : Nat} (h : ZeroRun row a b) :
    runLength row (b - 1) = b - a := by
  obtain ⟨apos, ordered, leader, _, isZero⟩ := h
  have last : cell row (b - 1) = false := isZero _ (by omega) (by omega)
  apply runLength_of_has
  refine ⟨by omega, ?_, ?_⟩
  · rw [backCell_before (by omega), show b - 1 - (b - a) = a - 1 by omega, leader, last]
    decide
  · intro k hk
    rw [backCell_before (by omega), last]
    exact isZero _ (by omega) (by omega)

theorem zeroRun_of_boundary {row : Row n} {b : Nat} (late : n + 1 ≤ b)
    (last : cell row (b - 1) = false) (boundary : cell row b = true) :
    ZeroRun row (b - runLength row (b - 1)) b := by
  have mixed : ∀ bit, row ≠ uniform n bit := by
    intro bit eq
    rw [eq] at last boundary
    cases bit <;> contradiction
  have h := hasRunLength_runLength mixed (b - 1)
  have length := h.bound
  have lengthPositive := h.1
  let a := b - runLength row (b - 1)
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · have diff := h.2.1
    rw [backCell_before (by omega), last, show b - 1 - runLength row (b - 1) = a - 1 by dsimp [a]; omega] at diff
    cases hl : cell row (a - 1) <;> simp_all
  · exact boundary
  · intro i left right
    have k : b - 1 - i < runLength row (b - 1) := by omega
    have bits := h.2.2 (b - 1 - i) k
    rwa [backCell_before (by omega), show b - 1 - (b - 1 - i) = i by omega, last] at bits

theorem endsOddZero_run {row : Row n} {b : Nat} (late : n + 1 ≤ b)
    (marker : endsOddZero row (b - 1) = true) :
    ZeroRun row (b - runLength row (b - 1)) b ∧ runLength row (b - 1) % 2 = 1 := by
  unfold endsOddZero at marker
  simp only [Bool.and_eq_true_iff, Bool.not_eq_true', decide_eq_true_eq] at marker
  obtain ⟨⟨last, boundary⟩, odd⟩ := marker
  exact ⟨zeroRun_of_boundary late last (by simpa only [show b - 1 + 1 = b by omega] using boundary), odd⟩

theorem readWord_zero {a : Nat → Bool} {i len : Nat} (allZero : ∀ j < len, a (i + j) = false) :
    readWord a i len = 0 := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [readWord, ih (fun j hj => allZero j (by omega)), allZero len (by omega)]
    rfl

theorem readWord_one (a : Nat → Bool) (i : Nat) : readWord a i 1 = (a i).toNat := by
  simp [readWord]

theorem readWord_bit (a : Nat → Bool) (i width offset : Nat) (fit : offset < width) :
    readWord a i width / 2 ^ offset % 2 = (a (i + (width - 1 - offset))).toNat := by
  have h := readWord_slice a i (width - 1 - offset) 1 offset
  rw [show width - 1 - offset + 1 + offset = width by omega, readWord_one] at h
  exact h

/-- Measure the zeros before the final bit, up to the amount visible in the word. -/
def visibleZeroRun (width word : Nat) : Nat :=
  (List.range (width - 1)).findIdx fun j => word / 2 ^ (j + 1) % 2 == 1

theorem visibleZeroRun_correct {row : Row n} {a b width : Nat} (run : ZeroRun row a b)
    (positive : 0 < width) (room : width ≤ b + 1) :
    visibleZeroRun width (readWord (cell row) (b + 1 - width) width) = min (b - a) (width - 1) := by
  let atBit j := readWord (cell row) (b + 1 - width) width / 2 ^ (j + 1) % 2 == 1
  have bitValue (j : Nat) (hi : j < width - 1) : atBit j = ((cell row (b - 1 - j)).toNat == 1) := by
    unfold atBit
    rw [readWord_bit _ _ _ _ (by omega), show b + 1 - width + (width - 1 - (j + 1)) = b - 1 - j by omega]
  have aLt : a < b := run.2.1
  have aPos : 0 < a := run.1
  have lessZero (j : Nat) (hj : j < b - a) (hWidth : j < width - 1) : atBit j = false := by
    rw [bitValue j hWidth, run.2.2.2.2 _ (by omega) (by omega)]
    rfl
  by_cases inside : b - a < width - 1
  · have boundary : atBit (b - a) = true := by
      rw [bitValue _ inside, show b - 1 - (b - a) = a - 1 by omega, run.2.2.1]
      rfl
    rw [Nat.min_eq_left (Nat.le_of_lt inside)]
    unfold visibleZeroRun
    change (List.range (width - 1)).findIdx atBit = b - a
    have fit : b - a < (List.range (width - 1)).length := by simpa using inside
    apply (List.findIdx_eq fit).mpr
    constructor
    · simpa only [List.getElem_range] using boundary
    · intro j hj
      simpa only [List.getElem_range] using lessZero j hj (by omega)
  · rw [Nat.min_eq_right (by omega)]
    unfold visibleZeroRun
    change (List.range (width - 1)).findIdx atBit = width - 1
    calc
      _ = (List.range (width - 1)).length := by
        apply List.findIdx_eq_length_of_false
        intro j hj
        have fit := List.mem_range.mp hj
        exact lessZero j (by omega) fit
      _ = _ := List.length_range

theorem movingStep_zero_interior {row : Row n} {a b j : Nat}
    (isZero : ∀ i, a ≤ i → i < b → cell row i = false) (left : a + 6 ≤ j) (right : j < b) :
    cell (movingStep row) j = false := by
  have fit : j - 6 + 6 = j := by omega
  have h := movingStep_fromLeft row (j - 6)
  rw [fit, readWord_zero (fun k hk => isZero _ (by omega) (by omega))] at h
  exact h

/-- Near the beginning of a sufficiently long zero run, positions four and five
    in the moving frame also update to zero. -/
theorem movingStep_zero_left {row : Row n} {a b : Nat} (run : ZeroRun row a b)
    (room : 2 ≤ a) (long : a + 6 ≤ b) (j : Nat) (left : a + 4 ≤ j) (right : j < b) :
    cell (movingStep row) j = false := by
  obtain ⟨_, _, leader, _, zeros⟩ := run
  by_cases middle : a + 6 ≤ j
  · exact movingStep_zero_interior zeros middle right
  have jCases : j = a + 4 ∨ j = a + 5 := by omega
  rcases jCases with rfl | rfl
  · have h := movingStep_fromLeft row (a - 2)
    rw [show a - 2 + 6 = a + 4 by omega] at h
    have zero : readWord (cell row) (a - 2 + 2) 5 = 0 :=
      readWord_zero (fun k hk => zeros _ (by omega) (by omega))
    have append : readWord (cell row) (a - 2) 7 = readWord (cell row) (a - 2) 2 * 32 + 0 := by
      rw [show (7 : Nat) = 2 + 5 by decide, readWord_append, zero]
    have firstBits : readWord (cell row) (a - 2) 2 = 2 * (cell row (a - 2)).toNat + 1 := by
      simp only [readWord, Nat.mul_zero, Nat.zero_add, Nat.add_zero, show a - 2 + 1 = a - 1 by omega, leader]
      rfl
    rw [append, firstBits] at h
    cases old : cell row (a - 2) <;> rw [old] at h <;> exact h
  · have h := movingStep_fromLeft row (a - 1)
    rw [show a - 1 + 6 = a + 5 by omega] at h
    have zero : readWord (cell row) (a - 1 + 1) 6 = 0 :=
      readWord_zero (fun k hk => zeros _ (by omega) (by omega))
    have append : readWord (cell row) (a - 1) 7 = 64 := by
      rw [show (7 : Nat) = 1 + 6 by decide, readWord_append, zero]
      simp only [readWord, Nat.mul_zero, Nat.zero_add, Nat.add_zero, leader]
      rfl
    rwa [append] at h

/-- A long input run followed by an output marker has an exact length difference.
    The left boundary condition is the reverse plateau check on five adjacent edges. -/
theorem long_run_drift {row : Row n} {a b j : Nat} (run : ZeroRun row a b)
    (room : 2 ≤ a) (long : 10 ≤ b - a)
    (plateau : cell (movingStep row) (a + 3) = false → cell (movingStep row) (a + 2) = true)
    (outputZeros : ∀ i, b ≤ i → i < b + j → cell (movingStep row) i = false)
    (outputOne : cell (movingStep row) (b + j) = true)
    (oddOld : (b - a) % 2 = 1) (oddNew : runLength (movingStep row) (b + j - 1) % 2 = 1) :
    (runLength (movingStep row) (b + j - 1) : Int) - ((b - a : Nat) : Int) =
      2 * ((((j : Nat) : Int) - 3) / 2) := by
  have zeros i (lo : a + 4 ≤ i) (hi : i < b + j) : cell (movingStep row) i = false := by
    by_cases p : i < b
    · exact movingStep_zero_left run room (by omega) i lo p
    · exact outputZeros i (by omega) hi
  by_cases atStart : cell (movingStep row) (a + 3) = false
  · have outputRun : ZeroRun (movingStep row) (a + 3) (b + j) := by
      refine ⟨by omega, by omega, ?_, outputOne, ?_⟩
      · simpa only [show a + 3 - 1 = a + 2 by omega] using plateau atStart
      · intro i lo hi
        by_cases eq : i = a + 3
        · rwa [eq]
        · exact zeros i (by omega) hi
    have len := outputRun.length
    rw [len] at oddNew ⊢
    omega
  · have outputRun : ZeroRun (movingStep row) (a + 4) (b + j) := by
      refine ⟨by omega, by omega, ?_, outputOne, zeros⟩
      rw [show a + 4 - 1 = a + 3 by omega]
      cases h : cell (movingStep row) (a + 3) <;> simp_all
    have len := outputRun.length
    rw [len] at oddNew ⊢
    omega

end RadiusThreeParity

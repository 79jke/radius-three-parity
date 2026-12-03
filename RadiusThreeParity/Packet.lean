import RadiusThreeParity.RunGeometry

namespace RadiusThreeParity

theorem runLength_at_least {row : Row n} {a b : Nat} (ordered : a < b)
    (zero : ∀ j, a ≤ j → j < b → cell row j = false) (next : cell row b = true) :
    b - a ≤ runLength row (b - 1) := by
  have last := zero (b - 1) (by omega) (by omega)
  have mixed : ∀ bit, row ≠ uniform n bit := by
    intro bit eq
    rw [eq] at last next
    cases bit <;> contradiction
  have run := hasRunLength_runLength mixed (b - 1)
  apply Nat.le_of_not_gt
  intro smaller
  have fit : runLength row (b - 1) ≤ b - 1 := by omega
  have diff := run.2.1
  rw [backCell_before fit, last, zero _ (by omega) (by omega)] at diff
  exact diff rfl

theorem readWord_true {a : Nat → Bool} {i len : Nat} (allOne : ∀ j < len, a (i + j) = true) :
    readWord a i len = 2 ^ len - 1 := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [readWord, ih (fun j hj => allOne j (by omega)), allOne len (by omega), Nat.pow_succ]
    have pos : 0 < 2 ^ len := Nat.pow_pos (by decide)
    change 2 * (2 ^ len - 1) + 1 = _
    omega

/-- The concrete singleton packet updates. The long-run boundary is at `b`.
    A one-run of width one becomes width two and vice versa. -/
theorem moving_packet_word {row : Row n} {b width : Nat} (room : 6 ≤ b)
    (shape : width = 1 ∨ width = 2)
    (input : readWord (cell row) (b - 6) (13 + width) = if width = 1 then 191 else 447) :
    readWord (cell (movingStep row)) b (7 + width) = if width = 1 then 13 else 5 := by
  have eq := outputWord_movingStep row (b - 6) (7 + width)
  rw [show b - 6 + 6 = b by omega, show 7 + width + 6 = 13 + width by omega, input] at eq
  rcases shape with rfl | rfl <;> exact eq.symm

theorem moving_packet_growth {row : Row n} {a b width : Nat} (run : ZeroRun row a b)
    (room : 6 ≤ a) (long : 17 ≤ b - a) (shape : width = 1 ∨ width = 2)
    (input : readWord (cell row) (b - 6) (13 + width) = if width = 1 then 191 else 447) :
    b - a + 2 * width - 2 ≤ runLength (movingStep row) (b + 2 * width + 1) := by
  have packet := moving_packet_word (by omega) shape input
  have zeroes (j : Nat) (left : b ≤ j) (right : j < b + 2 * width + 2) :
      cell (movingStep row) j = false := by
    let offset := b + 6 + width - j
    have fit : offset < 7 + width := by dsimp [offset]; omega
    have bit := readWord_bit (cell (movingStep row)) b (7 + width) offset fit
    rw [packet, show b + (7 + width - 1 - offset) = j by dsimp [offset]; omega] at bit
    have zero : (if width = 1 then 13 else 5) / 2 ^ offset % 2 = 0 := by
      rcases shape with rfl | rfl
      · have shift : 4 ≤ offset := by dsimp [offset]; omega
        have large : 2 ^ 4 ≤ 2 ^ offset := Nat.pow_le_pow_right (by decide : 0 < 2) shift
        rw [if_pos rfl, Nat.div_eq_of_lt (by omega)]
      · have shift : 3 ≤ offset := by dsimp [offset]; omega
        have large : 2 ^ 3 ≤ 2 ^ offset := Nat.pow_le_pow_right (by decide : 0 < 2) shift
        rw [if_neg (by decide), Nat.div_eq_of_lt (by omega)]
    rw [zero] at bit
    cases h : cell (movingStep row) j <;> simp_all
  have next : cell (movingStep row) (b + 2 * width + 2) = true := by
    have fit : 4 - width < 7 + width := by omega
    have bit := readWord_bit (cell (movingStep row)) b (7 + width) (4 - width) fit
    rw [packet, show b + (7 + width - 1 - (4 - width)) = b + 2 * width + 2 by omega] at bit
    have one : (if width = 1 then 13 else 5) / 2 ^ (4 - width) % 2 = 1 := by
      rcases shape with rfl | rfl <;> decide
    rw [one] at bit
    cases h : cell (movingStep row) (b + 2 * width + 2) with
    | false => rw [h] at bit; contradiction
    | true => rfl
  have bound := runLength_at_least (row := movingStep row) (a := a + 4) (b := b + 2 * width + 2)
    (by omega) (fun j lo hi => by
      by_cases middle : j < b
      · exact movingStep_zero_left run (by omega) (by omega) j lo middle
      · exact zeroes j (by omega) hi) next
  rw [show b + 2 * width + 2 - 1 = b + 2 * width + 1 by omega] at bound
  omega

end RadiusThreeParity

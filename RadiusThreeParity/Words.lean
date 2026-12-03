import RadiusThreeParity.GraphTrace

namespace RadiusThreeParity

/-- Read `width` consecutive bits, with the first bit most significant. -/
def readWord (a : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * readWord a i k + (a (i + k)).toNat

theorem readWord_lt (a : Nat → Bool) (i k : Nat) : readWord a i k < 2 ^ k := by
  induction k with
  | zero => simp [readWord]
  | succ k ih =>
    have bit : (a (i + k)).toNat ≤ 1 := by cases a (i + k) <;> decide
    rw [readWord, Nat.pow_succ]
    omega

theorem readWord_eq_of_agree (a b : Nat → Bool) (i j k : Nat)
    (agree : ∀ l < k, a (i + l) = b (j + l)) : readWord a i k = readWord b j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [readWord, readWord, agree k (by omega), ih (fun l hl => agree l (by omega))]

theorem readWord_append (a : Nat → Bool) (i l r : Nat) :
    readWord a i (l + r) = readWord a i l * 2 ^ r + readWord a (i + l) r := by
  induction r with
  | zero => simp [readWord]
  | succ r ih =>
    rw [Nat.add_succ]
    change 2 * readWord a i (l + r) + (a (i + (l + r))).toNat = _
    rw [ih, Nat.pow_succ, readWord, Nat.mul_add, ← Nat.add_assoc i l r]
    rw [Nat.mul_comm 2 (readWord a i l * 2 ^ r), Nat.mul_assoc, Nat.add_assoc]

/-- The length-`m` subword with `l` bits before it and `r` bits after it. -/
theorem readWord_slice (a : Nat → Bool) (i l m r : Nat) :
    readWord a i (l + m + r) / 2 ^ r % 2 ^ m = readWord a (i + l) m := by
  rw [readWord_append a i (l + m) r, Nat.add_comm,
    Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (readWord_lt ..),
    Nat.zero_add, readWord_append a i l m, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (readWord_lt ..)]

theorem cell_step_fromLeft (row : Row n) (i : Nat) :
    cell (step row) (i + 3) = localRule (readWord (cell row) i 7) := by
  let j := (i + 3) % (n + 1)
  let q := (i + 3) / (n + 1)
  have h : j + q * (n + 1) = i + 3 := by
    simpa only [j, q, Nat.mul_comm] using Nat.mod_add_div (i + 3) (n + 1)
  have aligned (k : Nat) : cell row (j + 3 * n + k) = cell row (i + k) := by
    calc
      _ = cell row ((j + 3 * n + k) + q * (n + 1)) := (cell_add_periods ..).symm
      _ = cell row ((i + k) + 3 * (n + 1)) := by congr 1 <;> omega
      _ = _ := cell_add_periods ..
  have first : cell row (j + 3 * n) = cell row i := aligned 0
  change step row ⟨j, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ = _
  simp only [step]
  rw [first, aligned 1, aligned 2, aligned 3, aligned 4, aligned 5, aligned 6]
  rfl

def outputWord (word width : Nat) : Nat :=
  readWord (fun i => localRule (word / 2 ^ (width - 1 - i) % 128)) 0 width

theorem outputWord_readWord (row : Row n) (i m : Nat) :
    outputWord (readWord (cell row) i (m + 6)) m = readWord (cell (step row)) (i + 3) m := by
  unfold outputWord
  apply readWord_eq_of_agree
  intro k hk
  simp only [Nat.zero_add]
  have width : k + 7 + (m - 1 - k) = m + 6 := by omega
  have slice := readWord_slice (cell row) i k 7 (m - 1 - k)
  rw [width] at slice
  change _ / _ % 128 = _ at slice
  rw [slice, show i + 3 + k = i + k + 3 by omega, cell_step_fromLeft]

theorem seqPeriod_readWord {a : Nat → Bool} (h : SeqPeriod a period) (width : Nat) :
    SeqPeriod (fun i => readWord a i width) period := by
  intro i
  apply readWord_eq_of_agree
  intro l _
  simpa only [Nat.add_right_comm i period l] using h (i + l)

theorem readWord_source (a : Nat → Bool) (i k : Nat) :
    readWord a i (k + 1) / 2 = readWord a i k := by
  rw [readWord, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide)]
  have bit : (a (i + k)).toNat < 2 := by cases a (i + k) <;> decide
  rw [Nat.div_eq_of_lt bit, Nat.zero_add]

theorem readWord_target (a : Nat → Bool) (i k : Nat) :
    readWord a i (k + 1) % 2 ^ k = readWord a (i + 1) k := by
  simpa only [Nat.add_comm k 1, Nat.pow_zero, Nat.div_one, Nat.add_zero] using
    readWord_slice a i 1 k 0

theorem readWord_center (a : Nat → Bool) (i m : Nat) :
    readWord a i (m + 6) / 8 % 2 ^ m = readWord a (i + 3) m := by
  simpa only [show 3 + m + 3 = m + 6 by omega] using readWord_slice a i 3 m 3

theorem readWord_last (a : Nat → Bool) (i k : Nat) :
    readWord a i (k + 1) % 2 = (a (i + k)).toNat := by
  rw [readWord, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by cases a (i + k) <;> decide)

theorem readWord_shift_to_end (a : Nat → Bool) (i l m : Nat) :
    readWord a i (l + m) % 2 ^ m = readWord a (i + l) m := by
  simpa only [Nat.pow_zero, Nat.div_one, Nat.add_zero] using readWord_slice a i l m 0

end RadiusThreeParity

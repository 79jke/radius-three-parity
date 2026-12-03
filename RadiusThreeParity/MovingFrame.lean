import RadiusThreeParity.Words

namespace RadiusThreeParity

/-- Shift the read index forward by `amount` on the cyclic row. -/
def rotate (row : Row n) (amount : Nat) : Row n := fun i => cell row (i.val + amount)

theorem cell_rotate (row : Row n) (amount i : Nat) :
    cell (rotate row amount) i = cell row (i + amount) := by
  change cell row (i % (n + 1) + amount) = _
  have periods := (seqPeriod_cell row).add_mul (i % (n + 1) + amount) (i / (n + 1))
  have decomp := Nat.mod_add_div i (n + 1)
  rw [Nat.mul_comm (i / (n + 1)) (n + 1), Nat.add_right_comm, decomp] at periods
  exact periods.symm

theorem row_ext_cell {row other : Row n} (h : ∀ i, cell row i = cell other i) : row = other := by
  funext i
  simpa only [cell_fin] using h i.val

@[simp] theorem rotate_zero (row : Row n) : rotate row 0 = row := by
  apply row_ext_cell
  intro i
  simp only [cell_rotate, Nat.add_zero]

theorem rotate_add (row : Row n) (a b : Nat) : rotate (rotate row a) b = rotate row (a + b) := by
  apply row_ext_cell
  intro i
  rw [cell_rotate, cell_rotate, cell_rotate, Nat.add_right_comm, Nat.add_assoc]

theorem rotate_periods (row : Row n) (k : Nat) : rotate row (k * (n + 1)) = row := by
  apply row_ext_cell
  intro i
  rw [cell_rotate, cell_add_periods]

theorem step_rotate (row : Row n) (amount : Nat) :
    step (rotate row amount) = rotate (step row) amount := by
  apply row_ext_cell
  intro i
  let j := i + 3 * n
  have center : j + 3 = i + 3 * (n + 1) := by dsimp [j]; omega
  have word : readWord (cell (rotate row amount)) j 7 = readWord (cell row) (j + amount) 7 := by
    apply readWord_eq_of_agree
    intro k _
    rw [cell_rotate, Nat.add_right_comm]
  have h : cell (step (rotate row amount)) (j + 3) = cell (rotate (step row) amount) (j + 3) := by
    rw [cell_step_fromLeft, word, cell_rotate, Nat.add_right_comm j 3 amount, cell_step_fromLeft]
  rwa [center, cell_add_periods, cell_add_periods] at h

/-- The radius-three rule in the frame that shifts right by three sites per update. -/
def movingStep (row : Row n) : Row n := rotate (step row) (3 * n)

theorem movingStep_fromLeft (row : Row n) (i : Nat) :
    cell (movingStep row) (i + 6) = localRule (readWord (cell row) i 7) := by
  rw [movingStep, cell_rotate, show i + 6 + 3 * n = (i + 3) + 3 * (n + 1) by omega,
    cell_add_periods, cell_step_fromLeft]

theorem outputWord_movingStep (row : Row n) (i m : Nat) :
    outputWord (readWord (cell row) i (m + 6)) m = readWord (cell (movingStep row)) (i + 6) m := by
  rw [outputWord_readWord]
  apply readWord_eq_of_agree
  intro k _
  rw [movingStep, cell_rotate, show i + 6 + k + 3 * n = (i + 3 + k) + 3 * (n + 1) by omega,
    cell_add_periods]

theorem evolve_rotate (row : Row n) (amount time : Nat) :
    evolve step (rotate row amount) time = rotate (evolve step row time) amount := by
  induction time with
  | zero => rfl
  | succ time ih => simp only [evolve, ih, step_rotate]

theorem recurrent_rotate {row : Row n} (h : Recurrent step row) (amount : Nat) :
    Recurrent step (rotate row amount) := by
  obtain ⟨t, positive, returns⟩ := h
  exact ⟨t, positive, by rw [evolve_rotate, returns]⟩

theorem evolve_movingStep (row : Row n) (t : Nat) :
    evolve movingStep row t = rotate (evolve step row t) (t * (3 * n)) := by
  induction t with
  | zero => simp only [evolve, Nat.zero_mul, rotate_zero]
  | succ t ih => simp only [evolve, movingStep, ih, step_rotate, rotate_add, Nat.succ_mul]

theorem evolve_mul_period {f : α → α} {a : α} {period : Nat}
    (h : evolve f a period = a) (k : Nat) : evolve f a (k * period) = a := by
  induction k with
  | zero => simp only [Nat.zero_mul, evolve]
  | succ k ih => rw [Nat.succ_mul, evolve_add, ih, h]

theorem recurrent_movingStep {row : Row n} (h : Recurrent step row) : Recurrent movingStep row := by
  obtain ⟨t, ht, period⟩ := h
  refine ⟨(n + 1) * t, Nat.mul_pos (Nat.zero_lt_succ n) ht, ?_⟩
  rw [evolve_movingStep, evolve_mul_period period,
    show (n + 1) * t * (3 * n) = (t * (3 * n)) * (n + 1) by ac_rfl, rotate_periods]

theorem recurrent_of_movingStep {row : Row n} (h : Recurrent movingStep row) : Recurrent step row := by
  obtain ⟨t, ht, period⟩ := h
  refine ⟨(n + 1) * t, Nat.mul_pos (Nat.zero_lt_succ n) ht, ?_⟩
  have returns := evolve_mul_period period (n + 1)
  rwa [evolve_movingStep,
    show (n + 1) * t * (3 * n) = (t * (3 * n)) * (n + 1) by ac_rfl, rotate_periods] at returns

end RadiusThreeParity

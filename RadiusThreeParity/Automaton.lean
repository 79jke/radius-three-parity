import Std

namespace RadiusThreeParity

/-- `Row n` is a binary configuration on a ring of length `n + 1`. -/
abbrev Row (n : Nat) := Fin (n + 1) → Bool

/-- Read a cell in the periodic extension of a row. -/
def cell (row : Row n) (i : Nat) : Bool :=
  row ⟨i % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

theorem cell_fin (row : Row n) (i : Fin (n + 1)) : cell row i.val = row i := by
  simp [cell, Nat.mod_eq_of_lt i.isLt]

theorem cell_add_periods (row : Row n) (i k : Nat) :
    cell row (i + k * (n + 1)) = cell row i := by
  simp [cell]

/-- Encode a word with the leftmost bit most significant. -/
def encode (bits : List Bool) : Nat :=
  bits.foldl (fun word bit => 2 * word + bit.toNat) 0

def ruleNumber : Nat := 0xD3FFD3902380C390D300EC90D08FC390

def localRule (word : Nat) : Bool := ruleNumber.testBit word

theorem localRule_eq_testBit (word : Nat) : localRule word = ruleNumber.testBit word :=
  rfl

/-- The current across the middle of a six-cell word. -/
def current (word : Nat) : Bool :=
  [4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 28, 30, 31, 36, 39, 42, 43,
   45, 56, 57, 58, 59, 60, 62, 63].contains word

/-- Kernel-check the decomposition of all 128 entries of the rule table. -/
theorem localRule_eq_current (a b c d e f g : Bool) :
    localRule (encode [a, b, c, d, e, f, g]) =
      (d ^^ (current (encode [a, b, c, d, e, f]) ^^
        current (encode [b, c, d, e, f, g]))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

/-- Synchronous update. The leftmost index is `i - 3` modulo `n + 1`. -/
def step (row : Row n) : Row n := fun i =>
  let j := i.val + 3 * n
  localRule (encode [cell row j, cell row (j + 1), cell row (j + 2), cell row (j + 3),
    cell row (j + 4), cell row (j + 5), cell row (j + 6)])

def bond (row : Row n) (i : Nat) : Bool :=
  let j := i + 3 * n
  current (encode [cell row j, cell row (j + 1), cell row (j + 2), cell row (j + 3),
    cell row (j + 4), cell row (j + 5)])

theorem step_eq_current (row : Row n) (i : Fin (n + 1)) :
    step row i = (row i ^^ (bond row i.val ^^ bond row (i.val + 1))) := by
  have center : i.val + 3 * n + 3 = i.val + 3 * (n + 1) := by omega
  have hc : cell row (i.val + 3 * n + 3) = row i := by
    rw [center, cell_add_periods, cell_fin]
  have shift : i.val + 1 + 3 * n = i.val + 3 * n + 1 := by omega
  conv =>
    lhs
    unfold step
    dsimp only
    rw [localRule_eq_current]
    arg 1
    rw [hc]
  simp only [bond, shift, Nat.add_assoc]

theorem bond_period (row : Row n) (i : Nat) : bond row (i + (n + 1)) = bond row i := by
  unfold bond
  dsimp only
  have period (k : Nat) : cell row (i + (n + 1) + 3 * n + k) = cell row (i + 3 * n + k) := by
    rw [show i + (n + 1) + 3 * n + k = (i + 3 * n + k) + 1 * (n + 1) by omega]
    apply cell_add_periods
  have h0 : cell row (i + (n + 1) + 3 * n) = cell row (i + 3 * n) := period 0
  rw [h0, period 1, period 2, period 3, period 4, period 5]

theorem cell_step (row : Row n) (i : Nat) :
    cell (step row) i = (cell row i ^^ (bond row i ^^ bond row (i + 1))) := by
  let j := i % (n + 1)
  let q := i / (n + 1)
  have hi : j + q * (n + 1) = i := by
    simpa only [j, q, Nat.mul_comm] using Nat.mod_add_div i (n + 1)
  have hbond (k : Nat) : bond row (k + q * (n + 1)) = bond row k := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, bond_period, ih]
  have hnext : j + 1 + q * (n + 1) = i + 1 := by omega
  change step row ⟨j, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ = _
  rw [step_eq_current, ← hbond j, ← hbond (j + 1), hi, hnext]
  rfl

/-- XOR of the first `k` terms of a sequence. -/
def xorPrefix (a : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => xorPrefix a k ^^ a k

def parity (row : Row n) : Bool := xorPrefix (cell row) (n + 1)

private theorem xor_shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem xorPrefix_xor (a b : Nat → Bool) (k : Nat) :
    xorPrefix (fun i => a i ^^ b i) k = (xorPrefix a k ^^ xorPrefix b k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [xorPrefix, ih, xor_shuffle]

private theorem xor_cancel (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem xorPrefix_current (a : Nat → Bool) (k : Nat) :
    xorPrefix (fun i => a i ^^ a (i + 1)) k = (a 0 ^^ a k) := by
  induction k with
  | zero => cases a 0 <;> rfl
  | succ k ih => simp only [xorPrefix, ih, xor_cancel]

theorem parity_step (row : Row n) : parity (step row) = parity row := by
  unfold parity
  rw [funext (cell_step row), xorPrefix_xor, xorPrefix_current]
  have h : bond row (n + 1) = bond row 0 := by simpa only [Nat.zero_add] using bond_period row 0
  rw [h]
  cases bond row 0 <;> cases xorPrefix (cell row) (n + 1) <;> rfl

def uniform (n : Nat) (bit : Bool) : Row n := fun _ => bit

@[simp] theorem step_uniform (n : Nat) (bit : Bool) :
    step (uniform n bit) = uniform n bit := by
  funext i
  rw [step_eq_current]
  cases bit <;> rfl

def evolve (stepFn : α → α) (initial : α) : Nat → α
  | 0 => initial
  | t + 1 => stepFn (evolve stepFn initial t)

theorem parity_evolve (row : Row n) (t : Nat) : parity (evolve step row t) = parity row := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [evolve, parity_step] using ih

theorem xorPrefix_const_odd (b : Bool) (k : Nat) :
    xorPrefix (fun _ => b) k = (if k % 2 = 1 then b else false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xorPrefix, ih]
    by_cases h : k % 2 = 1
    · have h' : (k + 1) % 2 ≠ 1 := by omega
      simp only [h, h', if_true, if_false]
      cases b <;> rfl
    · have h' : (k + 1) % 2 = 1 := by omega
      simp only [h, h', if_true, if_false]
      cases b <;> rfl

theorem parity_uniform_of_odd (n : Nat) (h : (n + 1) % 2 = 1) (bit : Bool) :
    parity (uniform n bit) = bit := by
  unfold parity
  change xorPrefix (fun _ => bit) (n + 1) = bit
  rw [xorPrefix_const_odd, if_pos h]

/-- The precise statement of the radius-three parity problem for this rule. -/
def SolvesParity : Prop :=
  ∀ (n : Nat), (n + 1) % 2 = 1 → ∀ (row : Row n),
    ∃ t : Nat, evolve step row t = uniform n (parity row)

/-- Recurrence criterion to discharge with the graph certificates. -/
def NoMixedOddCycles : Prop :=
  ∀ (n : Nat), (n + 1) % 2 = 1 → ∀ (row : Row n) (t : Nat),
    0 < t → evolve step row t = row → ∃ bit : Bool, row = uniform n bit

end RadiusThreeParity

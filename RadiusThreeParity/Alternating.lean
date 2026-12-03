import RadiusThreeParity.MovingFrame

namespace RadiusThreeParity

/-- Three seven-bit tables. The choice may change at every time step. -/
inductive ParityRule where
  | original | erase42 | eraseBoth
  deriving DecidableEq

namespace ParityRule

def number : ParityRule → Nat
  | .original => ruleNumber
  | .erase42 => 0xd3ffd79023b0c390d300e890d08fc390
  | .eraseBoth => 0xd3ffd7902390c390d300e490d0afc390

def bit (r : ParityRule) (w : Nat) : Bool := r.number.testBit w

def update (r : ParityRule) (x : Row n) : Row n := fun i =>
  r.bit (readWord (cell x) (i.val + 3 * n) 7)

/-- Reflection and interchange of the binary states do not identify any
two of the three tables. Reflecting reverses the seven neighborhood bits. -/
theorem inequivalent (r q : ParityRule) (different : r ≠ q) (mirror swap : Bool) :
    ∃ w : Fin 128, r.bit w ≠
      (swap ^^ q.bit (let v := if swap then 127 - w.val else w.val
        if mirror then readWord (fun i => v.testBit i) 0 7 else v)) := by
  cases r <;> cases q <;> try exact False.elim (different rfl)
  all_goals
    cases mirror <;> cases swap <;> first
      | exact ⟨58, by decide⟩
      | exact ⟨21, by decide⟩
      | exact ⟨42, by decide⟩

private abbrev word (x : Row n) (i k : Nat) := readWord (cell x) i k

private theorem cell_update (r : ParityRule) (x : Row n) (i : Nat) :
    cell (r.update x) i = r.bit (word x (i + 3 * n) 7) := by
  change r.bit (word x (i % (n + 1) + 3 * n) 7) = _
  apply congrArg r.bit
  simpa only [Nat.add_comm (3 * n)] using
    (((seqPeriod_readWord (seqPeriod_cell x) 7).shift (3 * n)).mod i)

theorem original_update (x : Row n) : original.update x = step x := by
  apply row_ext_cell
  intro i
  rw [cell_update, ← cell_add_periods (step x) i 3,
      show i + 3 * (n + 1) = i + 3 * n + 3 by omega, cell_step_fromLeft, localRule_eq_testBit]
  rfl

/-- Each modified table toggles the current through the indicated six-bit bonds. -/
private def toggle : ParityRule → Nat → Bool
  | .original, _ => false
  | .erase42, w => w == 42
  | .eraseBoth, w => w == 21 || w == 42

private theorem table_current (r : ParityRule) : ∀ w : Fin 128,
    r.bit w = (original.bit w ^^ (r.toggle (w / 2 : Nat) ^^ r.toggle (w % 64 : Nat))) := by
  cases r <;> native_decide

private def flux (r : ParityRule) (x : Row n) (i : Nat) := r.toggle (word x (i + 3 * n) 6)

private theorem cell_flux (r : ParityRule) (x : Row n) (i : Nat) :
    cell (r.update x) i = (cell (step x) i ^^ (flux r x i ^^ flux r x (i + 1))) := by
  rw [← original_update, cell_update, cell_update]
  have law := table_current r ⟨_, readWord_lt (cell x) (i + 3 * n) 7⟩
  simpa only [word, flux, readWord_source, readWord_target (cell x) (i + 3 * n) 6, Nat.add_right_comm i 1 (3 * n)] using law

theorem parity_update (r : ParityRule) (x : Row n) : parity (r.update x) = parity x := by
  unfold parity
  rw [funext (cell_flux r x), xorPrefix_xor, xorPrefix_current]
  have h : flux r x (n + 1) = flux r x 0 := by
    apply congrArg (toggle r)
    simpa [word, Nat.add_comm (n + 1)] using (seqPeriod_readWord (seqPeriod_cell x) 6 (3 * n))
  rw [h, Bool.xor_self, Bool.xor_false]
  exact parity_step x

/-- All six-bit windows in this part of a preimage must alternate. -/
private def offset : ParityRule → Nat
  | .original => 1
  | .erase42 => 0
  | .eraseBoth => 2

def extension : ParityRule → Nat
  | .original => 1
  | _ => 4

/-- The two alternating six-cell words in most-significant-bit-first order. -/
def alternating (w : Nat) : Prop := w = 21 ∨ w = 42

instance (w : Nat) : Decidable (alternating w) :=
  inferInstanceAs (Decidable (w = 21 ∨ w = 42))

private def outputSix (r : ParityRule) (w : Nat) :=
  readWord (fun k => r.bit (w / 2 ^ (5 - k) % 128)) 0 6

private theorem preimages (r : ParityRule) : ∀ w : Fin 4096,
    alternating (outputSix r w) → ∀ j : Fin 5, j.val ≤ r.extension →
    alternating ((w : Nat) / 2 ^ (6 - (r.offset + j)) % 64) := by
  cases r <;> native_decide

private theorem ancestors (r : ParityRule) (x : Row n) (i : Nat)
    (mark : alternating (word (r.update x) i 6)) (j : Nat) (hj : j ≤ r.extension) :
    alternating (word x (i + 3 * n + r.offset + j) 6) := by
  let a := i + 3 * n
  let w := word x a 12
  have output : outputSix r w = word (r.update x) i 6 := by
    apply readWord_eq_of_agree
    intro k hk
    rw [cell_update]
    have slice := readWord_slice (cell x) a k 7 (5 - k)
    rw [show k + 7 + (5 - k) = 12 by omega] at slice
    simp only [Nat.zero_add]
    change r.bit (word x a 12 / 2 ^ (5 - k) % 128) = _
    change word x a 12 / 2 ^ (5 - k) % 128 = word x (a + k) 7 at slice
    rw [slice, show a + k = i + k + 3 * n by dsimp [a]; omega]
  have fits : r.extension ≤ 4 := by cases r <;> decide
  have bound : r.offset + r.extension ≤ 6 := by cases r <;> decide
  have forced := preimages r ⟨w, readWord_lt ..⟩ (output ▸ mark) ⟨j, by omega⟩ hj
  let l := r.offset + j
  have slice := readWord_slice (cell x) a l 6 (6 - l)
  rw [show l + 6 + (6 - l) = 12 by dsimp [l]; omega] at slice
  change alternating (w / 2 ^ (6 - l) % 64) at forced
  change w / 2 ^ (6 - l) % 64 = word x (a + l) 6 at slice
  rw [slice] at forced
  simpa only [a, l, Nat.add_assoc] using forced

def trajectory (schedule : Nat → ParityRule) (x : Row n) : Nat → Row n
  | 0 => x
  | t + 1 => (schedule t).update (trajectory schedule x t)

/-- An alternating output interval requires this many extra input cells. -/
def extensionSum (schedule : Nat → ParityRule) : Nat → Nat
  | 0 => 0
  | t + 1 => extensionSum schedule t + (schedule t).extension

private def displacement (n : Nat) (s : Nat → ParityRule) : Nat → Nat
  | 0 => 0
  | t + 1 => displacement n s t + 3 * n + (s t).offset

/-- Consecutive overlapping alternating words form one alternating interval. -/
private theorem ancestry (s : Nat → ParityRule) (x : Row n) (t i : Nat)
    (mark : alternating (word (trajectory s x t) i 6)) :
    ∀ j ≤ extensionSum s t, alternating (word x (i + displacement n s t + j) 6) := by
  induction t generalizing i with
  | zero =>
    intro j bound
    have : j = 0 := Nat.eq_zero_of_le_zero bound
    simpa [this, displacement] using mark
  | succ t ih =>
    intro j bound
    simp only [extensionSum] at bound
    let d := min j (s t).extension
    have pre := ancestors _ _ _ mark d (Nat.min_le_right ..)
    have h := ih _ pre (j - d) (by dsimp [d]; omega)
    rwa [show i + 3 * n + (s t).offset + d + displacement n s t + (j - d) =
        i + displacement n s (t + 1) + j by simp only [displacement, d]; omega] at h

private theorem adjacent (x : Row n) (a d : Nat) (hd : d < 5)
    (mark : alternating (word x a 6)) : cell x (a + d + 1) = !cell x (a + d) := by
  have bitAt (i : Nat) (hi : i < 6) :
      (cell x (a + i)).toNat = word x a 6 / 2 ^ (5 - i) % 2 := by
    have slice := readWord_slice (cell x) a i 1 (5 - i)
    rw [show i + 1 + (5 - i) = 6 by omega] at slice
    simpa [word, readWord] using slice.symm
  have u := bitAt d (by omega)
  have v := bitAt (d + 1) (by omega)
  rw [← Nat.add_assoc] at v
  have indices : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  cases e : cell x (a + d) <;> cases f : cell x (a + d + 1) <;> try rfl
  all_goals
    rw [e] at u
    rw [f] at v
    rcases mark with h | h <;> rw [h] at u v <;>
      rcases indices with h | h | h | h | h <;> rw [h] at u v <;> contradiction

theorem alternatingWords_vanish (s : Nat → ParityRule) (x : Row n) (odd : (n + 1) % 2 = 1)
    (t : Nat) (long : n + 1 ≤ extensionSum s t + 5) (i : Nat) :
    ¬ alternating (readWord (cell (trajectory s x t)) i 6) := by
  intro mark
  let start := i + displacement n s t
  have flip (k : Nat) (hk : k < n + 1) :
      cell x (start + (k + 1)) = !cell x (start + k) := by
    let j := min k (extensionSum s t)
    have h := adjacent x (start + j) (k - j) (by dsimp [j]; omega)
      (ancestry s x t i mark j (Nat.min_le_right ..))
    rwa [show start + j + (k - j) = start + k by dsimp [j]; omega, Nat.add_assoc] at h
  have impossible := alternate_along (a := fun k => cell x (start + k)) flip
  simp [odd, seqPeriod_cell x start] at impossible

private theorem agrees (r : ParityRule) (x : Row n)
    (clean : ∀ i, word x i 6 ≠ 21 ∧ word x i 6 ≠ 42) : r.update x = step x := by
  have off (i : Nat) : flux r x i = false := by
    obtain ⟨a, b⟩ := clean (i + 3 * n)
    cases r <;> simp [flux, toggle, a, b]
  apply row_ext_cell
  intro i
  simp only [cell_flux, off, Bool.xor_self, Bool.xor_false]

/-- After at most `max 0 (L - 5)` rounds on an odd ring of length `L`, the next
update agrees with the original rule under every schedule. -/
theorem agrees_after (s : Nat → ParityRule) (x : Row n) (odd : (n + 1) % 2 = 1)
    (t : Nat) (enough : n + 1 ≤ t + 5) :
    trajectory s x (t + 1) = step (trajectory s x t) := by
  have lower (k : Nat) : k ≤ extensionSum s k := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have pos : 1 ≤ (s k).extension := by cases s k <;> decide
      simp only [extensionSum]
      omega
  apply agrees
  intro i
  have h := alternatingWords_vanish s x odd t (by have := lower t; omega) i
  exact ⟨fun a => h (Or.inl a), fun b => h (Or.inr b)⟩

theorem scheduledParity_of_solvesParity (base : SolvesParity) (s : Nat → ParityRule) (x : Row n)
    (odd : (n + 1) % 2 = 1) :
    ∃ t, ∀ k, trajectory s x (t + k) = uniform n (parity x) := by
  let t := n + 1 - 5
  have orbit (k : Nat) : trajectory s x (t + k) = evolve step (trajectory s x t) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc, agrees_after s x odd _ (by dsimp [t]; omega), ih]; rfl
  have par (j : Nat) : parity (trajectory s x j) = parity x := by
    induction j with
    | zero => rfl
    | succ j ih => exact (parity_update ..).trans ih
  obtain ⟨j, done⟩ := base n odd (trajectory s x t)
  refine ⟨t + j, fun k => ?_⟩
  rw [Nat.add_assoc, orbit, evolve_add, done, par]
  induction k with
  | zero => rfl
  | succ k ih => simp only [evolve, ih, step_uniform]

end ParityRule
end RadiusThreeParity

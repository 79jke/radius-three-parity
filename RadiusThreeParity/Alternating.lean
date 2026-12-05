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

/-- Balanced kernel-checked universal quantifier over `[start, start + 2 ^ bits)`. -/
private def checkBits (p : Nat → Bool) : Nat → Nat → Bool
  | 0, start => p start
  | bits + 1, start => checkBits p bits start && checkBits p bits (start + 2 ^ bits)

private theorem checkBits_sound {p : Nat → Bool} {bits start : Nat}
    (ok : checkBits p bits start = true) (i : Nat) (hi : i < 2 ^ bits) : p (start + i) = true := by
  induction bits generalizing start i with
  | zero =>
    have eq : i = 0 := by omega
    simpa only [checkBits, eq, Nat.add_zero] using ok
  | succ bits ih =>
    obtain ⟨lo, up⟩ := Bool.and_eq_true_iff.mp ok
    if low : i < 2 ^ bits then
      exact ih lo i low
    else
      have bound : i - 2 ^ bits < 2 ^ bits := by rw [Nat.pow_succ] at hi; omega
      have high := ih up (i - 2 ^ bits) bound
      rwa [show start + 2 ^ bits + (i - 2 ^ bits) = start + i by omega] at high

private theorem checkBits_zero {p : Nat → Bool} {bits : Nat}
    (ok : checkBits p bits 0 = true) {w : Nat} (hw : w < 2 ^ bits) : p w = true := by
  simpa only [Nat.zero_add] using checkBits_sound ok w hw

/-- Each modified table toggles the current through the indicated six-bit bonds. -/
private def toggle : ParityRule → Nat → Bool
  | .original, _ => false
  | .erase42, w => w == 42
  | .eraseBoth, w => w == 21 || w == 42

private def tableCurrentCheck (r : ParityRule) (w : Nat) : Bool :=
  r.bit w == (original.bit w ^^ (r.toggle (w / 2) ^^ r.toggle (w % 64)))

private theorem tableCurrentCheck_ok (r : ParityRule) :
    checkBits (tableCurrentCheck r) 7 0 = true := by
  cases r <;> rfl

private theorem table_current (r : ParityRule) : ∀ w : Fin 128,
    r.bit w = (original.bit w ^^ (r.toggle (w / 2 : Nat) ^^ r.toggle (w % 64 : Nat))) := by
  intro w
  exact beq_iff_eq.mp (checkBits_zero (tableCurrentCheck_ok r) w.isLt)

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

private def isAlt (w : Nat) : Bool := w == 21 || w == 42

private theorem alternating_of_isAlt {w : Nat} (h : isAlt w = true) : alternating w := by
  simp only [isAlt, Bool.or_eq_true, beq_iff_eq] at h
  exact h

private def preimageRange (r : ParityRule) (w : Nat) : Nat → Bool
  | 0 => isAlt (w / 2 ^ (6 - r.offset) % 64)
  | k + 1 => preimageRange r w k && isAlt (w / 2 ^ (6 - (r.offset + (k + 1))) % 64)

private theorem preimageRange_sound {r : ParityRule} {w k j : Nat}
    (ok : preimageRange r w k = true) (hj : j ≤ k) :
    alternating (w / 2 ^ (6 - (r.offset + j)) % 64) := by
  induction k with
  | zero =>
    have h0 : j = 0 := by omega
    subst h0
    simpa only [Nat.add_zero] using alternating_of_isAlt ok
  | succ k ih =>
    obtain ⟨prev, curr⟩ := Bool.and_eq_true_iff.mp ok
    if hle : j ≤ k then
      exact ih prev hle
    else
      have heq : j = k + 1 := by omega
      subst heq
      exact alternating_of_isAlt curr

/-- Expected alternating output bit at shift `d` given the leading output bit `firstBit`. -/
private def altTarget (firstBit : Bool) (d : Nat) : Bool :=
  if d % 2 == 1 then firstBit else !firstBit

/-- Prefix-pruning kernel check over all `rem`-bit extensions of `pref`. -/
private def checkAltExt (r : ParityRule) (post : Nat → Bool) :
    Nat → Nat → Bool → Bool
  | 0, w, _ => post w
  | rem + 1, pref, firstBit =>
    let b0 := 2 * pref
    let b1 := 2 * pref + 1
    let ok0 := if r.bit (b0 % 128) == altTarget firstBit rem then
      checkAltExt r post rem b0 firstBit else true
    let ok1 := if r.bit (b1 % 128) == altTarget firstBit rem then
      checkAltExt r post rem b1 firstBit else true
    ok0 && ok1

private theorem checkAltExt_sound {r : ParityRule} {post : Nat → Bool} {firstBit : Bool} :
    ∀ {rem pref ext : Nat}, ext < 2 ^ rem →
      checkAltExt r post rem pref firstBit = true →
      (∀ d < rem, r.bit ((pref * 2 ^ rem + ext) / 2 ^ d % 128) = altTarget firstBit d) →
      post (pref * 2 ^ rem + ext) = true := by
  intro rem
  induction rem with
  | zero =>
    intro pref ext hext ok _
    have h0 : ext = 0 := by omega
    simpa only [checkAltExt, h0, Nat.pow_zero, Nat.mul_one, Nat.add_zero] using ok
  | succ rem ih =>
    intro pref ext hext ok hbits
    obtain ⟨ok0, ok1⟩ := Bool.and_eq_true_iff.mp ok
    if hlow : ext < 2 ^ rem then
      have hw : pref * 2 ^ (rem + 1) + ext = (2 * pref) * 2 ^ rem + ext := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ rem) 2, ← Nat.mul_assoc, Nat.mul_comm pref 2]
      have hdiv : (pref * 2 ^ (rem + 1) + ext) / 2 ^ rem = 2 * pref := by
        rw [hw, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt hlow, Nat.zero_add]
      have hbit := hbits rem (by omega)
      rw [hdiv] at hbit
      have ok0' : checkAltExt r post rem (2 * pref) firstBit = true := by
        simpa only [hbit, beq_self_eq_true, ↓reduceIte] using ok0
      rw [hw]
      exact ih hlow ok0' (fun d hd => by rw [← hw]; exact hbits d (by omega))
    else
      have hhi : ext - 2 ^ rem < 2 ^ rem := by rw [Nat.pow_succ] at hext; omega
      have hsub : 2 ^ rem + (ext - 2 ^ rem) = ext := by omega
      have hw : pref * 2 ^ (rem + 1) + ext = (2 * pref + 1) * 2 ^ rem + (ext - 2 ^ rem) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ rem) 2, ← Nat.mul_assoc, Nat.mul_comm pref 2,
          Nat.add_mul, Nat.one_mul, Nat.add_assoc, hsub]
      have hdiv : (pref * 2 ^ (rem + 1) + ext) / 2 ^ rem = 2 * pref + 1 := by
        rw [hw, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt hhi, Nat.zero_add]
      have hbit := hbits rem (by omega)
      rw [hdiv] at hbit
      have ok1' : checkAltExt r post rem (2 * pref + 1) firstBit = true := by
        simpa only [hbit, beq_self_eq_true, ↓reduceIte] using ok1
      rw [hw]
      exact ih hhi ok1' (fun d hd => by rw [← hw]; exact hbits d (by omega))

private def preimagesCheck (r : ParityRule) (pref : Nat) : Bool :=
  checkAltExt r (fun w => preimageRange r w r.extension) 5 pref (r.bit pref)

private theorem preimagesCheck_ok (r : ParityRule) :
    checkBits (preimagesCheck r) 7 0 = true := by
  cases r <;> rfl

private theorem outputSix_bit (r : ParityRule) (w d : Nat) (hd : d < 6) :
    outputSix r w / 2 ^ d % 2 = (r.bit (w / 2 ^ d % 128)).toNat := by
  have slice := readWord_slice (fun k => r.bit (w / 2 ^ (5 - k) % 128)) 0 (5 - d) 1 d
  rw [show (5 - d) + 1 + d = 6 by omega] at slice
  simpa only [outputSix, Nat.zero_add, Nat.add_zero, readWord, Nat.mul_zero, Nat.pow_one,
    show 5 - (5 - d) = d by omega] using slice

private theorem preimages (r : ParityRule) : ∀ w : Fin 4096,
    alternating (outputSix r w) → ∀ j : Fin 5, j.val ≤ r.extension →
    alternating ((w : Nat) / 2 ^ (6 - (r.offset + j)) % 64) := by
  intro w halt j hj
  let pref := w.val / 32
  let ext := w.val % 32
  have hpref : pref < 2 ^ 7 := by dsimp [pref]; omega
  have hext : ext < 2 ^ 5 := by dsimp [ext]; omega
  have hw : pref * 2 ^ 5 + ext = w.val := by dsimp [pref, ext]; omega
  have ok := checkBits_zero (preimagesCheck_ok r) hpref
  have hbits : ∀ d < 5, r.bit ((pref * 2 ^ 5 + ext) / 2 ^ d % 128) = altTarget (r.bit pref) d := by
    intro d hd
    have hlead := outputSix_bit r w.val 5 (by omega)
    have hcur := outputSix_bit r w.val d (by omega)
    have hpref_eq : w.val / 2 ^ 5 % 128 = pref := by dsimp [pref]; omega
    rw [hpref_eq] at hlead
    rw [hw]
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases halt with h21 | h42
    · rw [h21] at hlead hcur
      have hb0 : r.bit pref = false := by cases hb : r.bit pref <;> simp [hb] at hlead <;> rfl
      rw [hb0]
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [Nat.pow_zero, Nat.div_one] at hcur ⊢;
         cases hb : r.bit _ <;> simp [hb, altTarget] at hcur ⊢)
    · rw [h42] at hlead hcur
      have hb0 : r.bit pref = true := by cases hb : r.bit pref <;> simp [hb] at hlead <;> rfl
      rw [hb0]
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [Nat.pow_zero, Nat.div_one] at hcur ⊢;
         cases hb : r.bit _ <;> simp [hb, altTarget] at hcur ⊢)
  have hpost := checkAltExt_sound hext ok hbits
  rw [hw] at hpost
  exact preimageRange_sound hpost hj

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

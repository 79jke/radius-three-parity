import RadiusThreeParity.Alternating

namespace RadiusThreeParity

/-- Four seven-bit tables obtained by toggling the six-bit bond current on any
subset of the two alternating words `{21, 42}` (`010101` and `101010`).

The first three constructors match `ParityRule`. The fourth (`erase21`) toggles
only bond `21`; it does not expand alternating intervals in one step (the
thirteen-bit word `1011101010111` maps to `1010101` with no extra flanking
alternating six-bit word), so arbitrary four-rule switching is established here
via a strided-comb-without-`1111` backward invariant instead. -/
inductive ParityRule4 where
  | original | erase42 | eraseBoth | erase21
  deriving DecidableEq

namespace ParityRule4

def number : ParityRule4 → Nat
  | .original => ruleNumber
  | .erase42 => 0xd3ffd79023b0c390d300e890d08fc390
  | .eraseBoth => 0xd3ffd7902390c390d300e490d0afc390
  | .erase21 => 0xd3ffd39023a0c390d300e090d0afc390

def bit (r : ParityRule4) (w : Nat) : Bool := r.number.testBit w

def update (r : ParityRule4) (x : Row n) : Row n := fun i =>
  r.bit (readWord (cell x) (i.val + 3 * n) 7)

/-- Embed the three-rule family into the four-rule family. -/
def ofParityRule : ParityRule → ParityRule4
  | .original => .original
  | .erase42 => .erase42
  | .eraseBoth => .eraseBoth

theorem ofParityRule_update (r : ParityRule) (x : Row n) :
    (ofParityRule r).update x = r.update x := by
  cases r <;> rfl

/-- Reflection and interchange of the binary states do not identify any
two of the four tables. Reflecting reverses the seven neighborhood bits. -/
theorem inequivalent (r q : ParityRule4) (different : r ≠ q) (mirror swap : Bool) :
    ∃ w : Fin 128, r.bit w ≠
      (swap ^^ q.bit (let v := if swap then 127 - w.val else w.val
        if mirror then readWord (fun i => v.testBit i) 0 7 else v)) := by
  cases r <;> cases q <;> try exact False.elim (different rfl)
  all_goals
    cases mirror <;> cases swap <;> first
      | exact ⟨58, by decide⟩
      | exact ⟨21, by decide⟩
      | exact ⟨42, by decide⟩
      | exact ⟨43, by decide⟩

private abbrev word (x : Row n) (i k : Nat) := readWord (cell x) i k

private theorem cell_update (r : ParityRule4) (x : Row n) (i : Nat) :
    cell (r.update x) i = r.bit (word x (i + 3 * n) 7) := by
  change r.bit (word x (i % (n + 1) + 3 * n) 7) = _
  apply congrArg r.bit
  simpa only [Nat.add_comm (3 * n)] using
    (((seqPeriod_readWord (seqPeriod_cell x) 7).shift (3 * n)).mod i)

private theorem cell_update_fromLeft (r : ParityRule4) (x : Row n) (i : Nat) :
    cell (r.update x) (i + 3) = r.bit (word x i 7) := by
  rw [cell_update]
  apply congrArg r.bit
  have h := (seqPeriod_readWord (seqPeriod_cell x) 7).add_mul i 3
  simpa only [show i + 3 * (n + 1) = i + 3 + 3 * n by omega] using h

theorem original_update (x : Row n) : original.update x = step x :=
  ParityRule.original_update x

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
private def toggle : ParityRule4 → Nat → Bool
  | .original, _ => false
  | .erase42, w => w == 42
  | .eraseBoth, w => w == 21 || w == 42
  | .erase21, w => w == 21

private def tableCurrentCheck (r : ParityRule4) (w : Nat) : Bool :=
  r.bit w == (original.bit w ^^ (r.toggle (w / 2) ^^ r.toggle (w % 64)))

private theorem tableCurrentCheck_ok (r : ParityRule4) :
    checkBits (tableCurrentCheck r) 7 0 = true := by
  cases r <;> rfl

private theorem table_current (r : ParityRule4) : ∀ w : Fin 128,
    r.bit w = (original.bit w ^^ (r.toggle (w / 2 : Nat) ^^ r.toggle (w % 64 : Nat))) := by
  intro w
  exact beq_iff_eq.mp (checkBits_zero (tableCurrentCheck_ok r) w.isLt)

private def flux (r : ParityRule4) (x : Row n) (i : Nat) := r.toggle (word x (i + 3 * n) 6)

private theorem cell_flux (r : ParityRule4) (x : Row n) (i : Nat) :
    cell (r.update x) i = (cell (step x) i ^^ (flux r x i ^^ flux r x (i + 1))) := by
  rw [← original_update, cell_update, cell_update]
  have law := table_current r ⟨_, readWord_lt (cell x) (i + 3 * n) 7⟩
  simpa only [word, flux, readWord_source, readWord_target (cell x) (i + 3 * n) 6,
    Nat.add_right_comm i 1 (3 * n)] using law

theorem parity_update (r : ParityRule4) (x : Row n) : parity (r.update x) = parity x := by
  unfold parity
  rw [funext (cell_flux r x), xorPrefix_xor, xorPrefix_current]
  have h : flux r x (n + 1) = flux r x 0 := by
    apply congrArg (toggle r)
    simpa [word, Nat.add_comm (n + 1)] using (seqPeriod_readWord (seqPeriod_cell x) 6 (3 * n))
  rw [h, Bool.xor_self, Bool.xor_false]
  exact parity_step x

/-- Output word of width `m` produced from an `(m + 6)`-bit input word `w`. -/
private def outputWordR (r : ParityRule4) (w m : Nat) : Nat :=
  readWord (fun k => r.bit (w / 2 ^ (m - 1 - k) % 128)) 0 m

private theorem outputWordR_readWord (r : ParityRule4) (x : Row n) (a m : Nat) :
    outputWordR r (word x a (m + 6)) m = word (r.update x) (a + 3) m := by
  unfold outputWordR
  apply readWord_eq_of_agree
  intro k hk
  simp only [Nat.zero_add]
  have slice := readWord_slice (cell x) a k 7 (m - 1 - k)
  rw [show k + 7 + (m - 1 - k) = m + 6 by omega] at slice
  change r.bit (word x a (m + 6) / 2 ^ (m - 1 - k) % 128) = _
  change word x a (m + 6) / 2 ^ (m - 1 - k) % 128 = word x (a + k) 7 at slice
  rw [slice, show a + 3 + k = (a + k) + 3 by omega, cell_update_fromLeft]

private theorem outputWordR_bit (r : ParityRule4) (w m d : Nat) (hd : d < m) :
    outputWordR r w m / 2 ^ d % 2 = (r.bit (w / 2 ^ d % 128)).toNat := by
  have slice := readWord_slice (fun k => r.bit (w / 2 ^ (m - 1 - k) % 128)) 0 (m - 1 - d) 1 d
  rw [show (m - 1 - d) + 1 + d = m by omega] at slice
  simpa only [outputWordR, Nat.zero_add, Nat.add_zero, readWord, Nat.mul_zero, Nat.pow_one,
    show m - 1 - (m - 1 - d) = d by omega] using slice

/-- Explicit witness that `erase21` does not strictly expand seven-bit alternating blocks
in one step: input `1011101010111` (`5975`) produces output `1010101` (`85`), while
neither adjacent shifted six-bit window (`110101 = 53` at start 3, `101011 = 43` at start 6)
is alternating. -/
theorem erase21_nonExpanding_witness :
    outputWordR .erase21 0b1011101010111 7 = 85 ∧
      ¬ ParityRule.alternating (0b1011101010111 / 2 ^ 4 % 64) ∧
      ¬ ParityRule.alternating (0b1011101010111 / 2 ^ 1 % 64) := by
  decide

/-- Prefix-pruning kernel check over all `rem`-bit extensions of `pref`. -/
private def checkExt (r : ParityRule4) (target : Nat → Bool) (post : Nat → Bool) :
    Nat → Nat → Bool
  | 0, w => post w
  | rem + 1, pref =>
    let b0 := 2 * pref
    let b1 := 2 * pref + 1
    let ok0 := if r.bit (b0 % 128) == target rem then checkExt r target post rem b0 else true
    let ok1 := if r.bit (b1 % 128) == target rem then checkExt r target post rem b1 else true
    ok0 && ok1

private theorem checkExt_sound {r : ParityRule4} {target : Nat → Bool} {post : Nat → Bool} :
    ∀ {rem pref ext : Nat}, ext < 2 ^ rem →
      checkExt r target post rem pref = true →
      (∀ d < rem, r.bit ((pref * 2 ^ rem + ext) / 2 ^ d % 128) = target d) →
      post (pref * 2 ^ rem + ext) = true := by
  intro rem
  induction rem with
  | zero =>
    intro pref ext hext ok _
    have h0 : ext = 0 := by omega
    simpa only [checkExt, h0, Nat.pow_zero, Nat.mul_one, Nat.add_zero] using ok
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
      have ok0' : checkExt r target post rem (2 * pref) = true := by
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
      have ok1' : checkExt r target post rem (2 * pref + 1) = true := by
        simpa only [hbit, beq_self_eq_true, ↓reduceIte] using ok1
      rw [hw]
      exact ih hhi ok1' (fun d hd => by rw [← hw]; exact hbits d (by omega))

/-- Starting offset of a forced `1010101` (`85`) anchor inside a 12-bit preimage of
`21` (`is42 = false`) or `42` (`is42 = true`). -/
private def altAnchorOffset : ParityRule4 → Bool → Nat
  | .original, false => 2
  | .original, true => 1
  | .erase42, false => 1
  | .erase42, true => 0
  | .eraseBoth, false => 2
  | .eraseBoth, true => 1
  | .erase21, false => 3
  | .erase21, true => 4

private def altTarget (firstBit : Bool) (d : Nat) : Bool :=
  if d % 2 == 1 then firstBit else !firstBit

private def anchorOfAltCheck (r : ParityRule4) (pref : Nat) : Bool :=
  let firstBit := r.bit pref
  let shift := 5 - altAnchorOffset r firstBit
  checkExt r (altTarget firstBit) (fun w => (w / 2 ^ shift % 128) == 85) 5 pref

private theorem anchorOfAltCheck_ok (r : ParityRule4) :
    checkBits (anchorOfAltCheck r) 7 0 = true := by
  cases r <;> rfl

private theorem preimage_anchor_of_alt (r : ParityRule4) {w : Nat} (hw : w < 4096)
    (halt : ParityRule.alternating (outputWordR r w 6)) :
    ∃ l ≤ 5, w / 2 ^ (5 - l) % 128 = 85 := by
  let pref := w / 32
  let ext := w % 32
  have hpref : pref < 2 ^ 7 := by dsimp [pref]; omega
  have hext : ext < 2 ^ 5 := by dsimp [ext]; omega
  have hdecomp : pref * 2 ^ 5 + ext = w := by dsimp [pref, ext]; omega
  have ok := checkBits_zero (anchorOfAltCheck_ok r) hpref
  have hbits : ∀ d < 5, r.bit ((pref * 2 ^ 5 + ext) / 2 ^ d % 128) = altTarget (r.bit pref) d := by
    intro d hd
    have hlead := outputWordR_bit r w 6 5 (by omega)
    have hcur := outputWordR_bit r w 6 d (by omega)
    have hpref_eq : w / 2 ^ 5 % 128 = pref := by dsimp [pref]; omega
    rw [hpref_eq] at hlead
    rw [hdecomp]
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
  have hpost := checkExt_sound hext ok hbits
  rw [hdecomp] at hpost
  refine ⟨altAnchorOffset r (r.bit pref), ?_, beq_iff_eq.mp hpost⟩
  generalize r.bit pref = b
  cases r <;> cases b <;> decide

/-- Leftward seed position (`1` for shift `-2`, `2` for shift `-1`) inside a 13-bit
preimage of `1010101` (`85`) or a 9-bit comb propagation window. -/
private def seedPos : ParityRule4 → Nat
  | .original | .eraseBoth => 1
  | .erase42 | .erase21 => 2

private def anchorBackCheck (r : ParityRule4) (pref : Nat) : Bool :=
  if r.bit pref then
    let p := r.seedPos
    checkExt r (fun d => d % 2 == 0)
      (fun w => (w / 2 ^ (12 - p) % 2 == 1) && (w / 2 ^ (4 - p) % 128 == 85)) 6 pref
  else
    true

private theorem anchorBackCheck_ok (r : ParityRule4) :
    checkBits (anchorBackCheck r) 7 0 = true := by
  cases r <;> rfl

private theorem preimage_anchor_back (r : ParityRule4) {w : Nat} (hw : w < 8192)
    (h85 : outputWordR r w 7 = 85) :
    w / 2 ^ (12 - r.seedPos) % 2 = 1 ∧ w / 2 ^ (4 - r.seedPos) % 128 = 85 := by
  let pref := w / 64
  let ext := w % 64
  have hpref : pref < 2 ^ 7 := by dsimp [pref]; omega
  have hext : ext < 2 ^ 6 := by dsimp [ext]; omega
  have hdecomp : pref * 2 ^ 6 + ext = w := by dsimp [pref, ext]; omega
  have ok := checkBits_zero (anchorBackCheck_ok r) hpref
  have hlead := outputWordR_bit r w 7 6 (by omega)
  have hpref_eq : w / 2 ^ 6 % 128 = pref := by dsimp [pref]; omega
  rw [h85, hpref_eq] at hlead
  have hb0 : r.bit pref = true := by cases hb : r.bit pref <;> simp [hb] at hlead <;> rfl
  have ok' : checkExt r (fun d => d % 2 == 0)
      (fun w => (w / 2 ^ (12 - r.seedPos) % 2 == 1) && (w / 2 ^ (4 - r.seedPos) % 128 == 85))
      6 pref = true := by
    simpa only [anchorBackCheck, hb0, ↓reduceIte] using ok
  have hbits : ∀ d < 6, r.bit ((pref * 2 ^ 6 + ext) / 2 ^ d % 128) = (d % 2 == 0) := by
    intro d hd
    have hcur := outputWordR_bit r w 7 d (by omega)
    rw [h85] at hcur
    rw [hdecomp]
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [Nat.pow_zero, Nat.div_one] at hcur ⊢;
       cases hb : r.bit _ <;> simp [hb] at hcur ⊢)
  have hpost := checkExt_sound hext ok' hbits
  rw [hdecomp] at hpost
  obtain ⟨hseed, hsub⟩ := Bool.and_eq_true_iff.mp hpost
  exact ⟨beq_iff_eq.mp hseed, beq_iff_eq.mp hsub⟩

private def bitAt9 (w pos : Nat) : Bool := w / 2 ^ (8 - pos) % 2 == 1

private def combStepCheck (r : ParityRule4) (w : Nat) : Bool :=
  let p := r.seedPos
  if bitAt9 w (p + 2) && bitAt9 w (p + 4) && bitAt9 w (p + 6) &&
      !(bitAt9 w (p + 3) && bitAt9 w (p + 5)) then
    if r.bit (w / 4 % 128) && r.bit (w % 128) then
      bitAt9 w p && !(bitAt9 w (p + 1) && bitAt9 w (p + 3))
    else
      true
  else
    true

private theorem combStepCheck_ok (r : ParityRule4) :
    checkBits (combStepCheck r) 9 0 = true := by
  cases r <;> rfl

private theorem comb_step_bits (r : ParityRule4) {w : Nat} (hw : w < 512)
    (ho0 : r.bit (w / 4 % 128) = true) (ho2 : r.bit (w % 128) = true)
    (hb2 : bitAt9 w (r.seedPos + 2) = true)
    (hb4 : bitAt9 w (r.seedPos + 4) = true)
    (hb6 : bitAt9 w (r.seedPos + 6) = true)
    (hno : ¬ (bitAt9 w (r.seedPos + 3) = true ∧ bitAt9 w (r.seedPos + 5) = true)) :
    bitAt9 w r.seedPos = true ∧
      ¬ (bitAt9 w (r.seedPos + 1) = true ∧ bitAt9 w (r.seedPos + 3) = true) := by
  have ok := checkBits_zero (combStepCheck_ok r) hw
  have hnoBool : (bitAt9 w (r.seedPos + 3) && bitAt9 w (r.seedPos + 5)) = false := by
    cases h3 : bitAt9 w (r.seedPos + 3) <;> cases h5 : bitAt9 w (r.seedPos + 5)
    · rfl
    · rfl
    · rfl
    · exact False.elim (hno ⟨h3, h5⟩)
  simp only [combStepCheck, hb2, hb4, hb6, hnoBool, ho0, ho2,
    Bool.and_true, Bool.not_false, ↓reduceIte] at ok
  obtain ⟨hp, hno'⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨hp, ?_⟩
  intro ⟨h1, h3⟩
  simp [h1, h3] at hno'

private theorem cell_eq_bitAt9 (x : Row n) (c pos : Nat) (hpos : pos ≤ 8) :
    bitAt9 (word x c 9) pos = cell x (c + pos) := by
  have slice := readWord_slice (cell x) c pos 1 (8 - pos)
  rw [show pos + 1 + (8 - pos) = 9 by omega] at slice
  have hbit : word x c 9 / 2 ^ (8 - pos) % 2 = (cell x (c + pos)).toNat := by
    simpa only [word, readWord, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.pow_one] using slice
  unfold bitAt9
  rw [hbit]
  cases cell x (c + pos) <;> rfl

private theorem cell_of_word85 (x : Row n) (b d : Nat) (h85 : word x b 7 = 85) (hd : d < 7) :
    cell x (b + d) = (d % 2 == 0) := by
  have slice := readWord_slice (cell x) b d 1 (6 - d)
  rw [show d + 1 + (6 - d) = 7 by omega] at slice
  have hbit : word x b 7 / 2 ^ (6 - d) % 2 = (cell x (b + d)).toNat := by
    simpa only [word, readWord, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.pow_one] using slice
  rw [h85] at hbit
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [Nat.add_zero] at hbit ⊢;
     cases hc : cell x _ <;> simp [hc] at hbit ⊢)

/-- A stride-2 comb of `1`s from `a` to `a + 2 * k + 6`, ending in the seven-bit
alternating anchor `1010101` (`85`) at `a + 2 * k`, with no two consecutive
off-parity bits both equal to `true`. -/
private structure CombAnchor (x : Row n) (a k : Nat) : Prop where
  anchor : word x (a + 2 * k) 7 = 85
  ones : ∀ j ≤ k + 3, cell x (a + 2 * j) = true
  no1111 : ∀ j ≤ k + 1, ¬ (cell x (a + 2 * j + 1) = true ∧ cell x (a + 2 * j + 3) = true)

private theorem combAnchor_of_word85 (x : Row n) (a : Nat) (h85 : word x a 7 = 85) :
    CombAnchor x a 0 where
  anchor := by simpa only [Nat.mul_zero, Nat.add_zero] using h85
  ones := by
    intro j hj
    have h := cell_of_word85 x a (2 * j) h85 (by omega)
    simpa only [show (2 * j) % 2 = 0 by omega, beq_self_eq_true] using h
  no1111 := by
    intro j hj ⟨h1, _⟩
    have h := cell_of_word85 x a (2 * j + 1) h85 (by omega)
    have hmod : ((2 * j + 1) % 2 == 0) = false := by
      have : (2 * j + 1) % 2 = 1 := by omega
      simp [this]
    rw [hmod, ← Nat.add_assoc] at h
    rw [h] at h1
    exact Bool.noConfusion h1

private theorem combAnchor_shift_period (x : Row n) {a k : Nat} (h : CombAnchor x a k) (m : Nat) :
    CombAnchor x (a + m * (n + 1)) k where
  anchor := by
    rw [Nat.add_right_comm]
    simpa only [(seqPeriod_readWord (seqPeriod_cell x) 7).add_mul (a + 2 * k) m] using h.anchor
  ones := by
    intro j hj
    rw [Nat.add_right_comm, cell_add_periods]
    exact h.ones j hj
  no1111 := by
    intro j hj
    rw [show a + m * (n + 1) + 2 * j + 1 = (a + 2 * j + 1) + m * (n + 1) by omega,
      cell_add_periods,
      show a + m * (n + 1) + 2 * j + 3 = (a + 2 * j + 3) + m * (n + 1) by omega,
      cell_add_periods]
    exact h.no1111 j hj

private theorem combAnchor_of_alt (r : ParityRule4) (x : Row n) (i : Nat)
    (halt : ParityRule.alternating (word (r.update x) i 6)) :
    ∃ a, CombAnchor x a 0 := by
  let c := i + 3 * n
  have hout : outputWordR r (word x c 12) 6 = word (r.update x) i 6 := by
    rw [outputWordR_readWord]
    have hper := (seqPeriod_readWord (seqPeriod_cell (r.update x)) 6).add_mul i 3
    simpa only [c, show i + 3 * n + 3 = i + 3 * (n + 1) by omega] using hper
  obtain ⟨l, hl, hsub⟩ := preimage_anchor_of_alt r (readWord_lt (cell x) c 12) (hout ▸ halt)
  have slice := readWord_slice (cell x) c l 7 (5 - l)
  rw [show l + 7 + (5 - l) = 12 by omega] at slice
  change word x c 12 / 2 ^ (5 - l) % 128 = word x (c + l) 7 at slice
  rw [slice] at hsub
  exact ⟨c + l, combAnchor_of_word85 x (c + l) hsub⟩

private theorem combAnchor_back (r : ParityRule4) (x : Row n) {a k : Nat}
    (h : CombAnchor (r.update x) a k) :
    ∃ a', CombAnchor x a' (k + 1) := by
  let c := a + 3 * n
  have hshift : CombAnchor (r.update x) (c + 3) k := by
    simpa only [c, show a + 3 * n + 3 = a + 3 * (n + 1) by omega] using
      combAnchor_shift_period (r.update x) h 3
  let b := c + 2 * k
  have hout7 : outputWordR r (word x b 13) 7 = 85 := by
    rw [outputWordR_readWord]
    simpa only [b, show c + 2 * k + 3 = c + 3 + 2 * k by omega] using hshift.anchor
  obtain ⟨hseed, hanch⟩ := preimage_anchor_back r (readWord_lt (cell x) b 13) hout7
  have hp_le : r.seedPos ≤ 2 := by cases r <;> decide
  have hseedCell : cell x (b + r.seedPos) = true := by
    have slice := readWord_slice (cell x) b r.seedPos 1 (12 - r.seedPos)
    rw [show r.seedPos + 1 + (12 - r.seedPos) = 13 by omega] at slice
    have hbit : word x b 13 / 2 ^ (12 - r.seedPos) % 2 = (cell x (b + r.seedPos)).toNat := by
      simpa only [word, readWord, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.pow_one] using slice
    rw [hseed] at hbit
    cases hc : cell x (b + r.seedPos) <;> simp [hc] at hbit ⊢
  have hanchWord : word x (b + (r.seedPos + 2)) 7 = 85 := by
    have slice := readWord_slice (cell x) b (r.seedPos + 2) 7 (4 - r.seedPos)
    rw [show (r.seedPos + 2) + 7 + (4 - r.seedPos) = 13 by omega] at slice
    change word x b 13 / 2 ^ (4 - r.seedPos) % 128 = word x (b + (r.seedPos + 2)) 7 at slice
    rw [← slice]
    exact hanch
  let a' := c + r.seedPos
  have hanchor' : word x (a' + 2 * (k + 1)) 7 = 85 := by
    simpa only [a', b, show c + r.seedPos + 2 * (k + 1) = c + 2 * k + (r.seedPos + 2) by omega]
      using hanchWord
  have htail_one : ∀ j, k ≤ j → j ≤ k + 4 → cell x (a' + 2 * j) = true := by
    intro j hkj hj4
    if hjk : j = k then
      rw [hjk]
      simpa only [a', b, Nat.add_right_comm c r.seedPos (2 * k)] using hseedCell
    else
      have hd : 2 * (j - (k + 1)) < 7 := by omega
      have hc := cell_of_word85 x (a' + 2 * (k + 1)) (2 * (j - (k + 1))) hanchor' hd
      rw [show (2 * (j - (k + 1))) % 2 = 0 by omega,
        show a' + 2 * (k + 1) + 2 * (j - (k + 1)) = a' + 2 * j by omega] at hc
      exact hc
  have htail_no1111 : ∀ j, k ≤ j → j ≤ k + 2 →
      ¬ (cell x (a' + 2 * j + 1) = true ∧ cell x (a' + 2 * j + 3) = true) := by
    intro j hkj hj2 ⟨_, h3⟩
    have hd : 2 * (j - k) + 1 < 7 := by omega
    have hc := cell_of_word85 x (a' + 2 * (k + 1)) (2 * (j - k) + 1) hanchor' hd
    rw [show (2 * (j - k) + 1) % 2 = 1 by omega,
      show a' + 2 * (k + 1) + (2 * (j - k) + 1) = a' + 2 * j + 3 by omega] at hc
    simp [hc] at h3
  have sweep : ∀ m ≤ k,
      (∀ j, k - m ≤ j → j ≤ k + 4 → cell x (a' + 2 * j) = true) ∧
      (∀ j, k - m ≤ j → j ≤ k + 2 →
        ¬ (cell x (a' + 2 * j + 1) = true ∧ cell x (a' + 2 * j + 3) = true)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa only [Nat.sub_zero] using ⟨htail_one, htail_no1111⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih_one, ih_no⟩ := ih (by omega)
      let j0 := k - (m + 1)
      have hj0_lt : j0 < k := by dsimp [j0]; omega
      let w := word x (c + 2 * j0) 9
      have hw_lt : w < 512 := readWord_lt (cell x) (c + 2 * j0) 9
      have ho0 : r.bit (w / 4 % 128) = true := by
        have slice := readWord_slice (cell x) (c + 2 * j0) 0 7 2
        rw [show 0 + 7 + 2 = 9 by omega, Nat.add_zero] at slice
        change w / 4 % 128 = word x (c + 2 * j0) 7 at slice
        rw [slice, ← cell_update_fromLeft]
        simpa only [show c + 2 * j0 + 3 = c + 3 + 2 * j0 by omega] using hshift.ones j0 (by omega)
      have ho2 : r.bit (w % 128) = true := by
        have slice := readWord_slice (cell x) (c + 2 * j0) 2 7 0
        rw [show 2 + 7 + 0 = 9 by omega, Nat.pow_zero, Nat.div_one] at slice
        change w % 128 = word x (c + 2 * j0 + 2) 7 at slice
        rw [slice, ← cell_update_fromLeft]
        simpa only [show c + 2 * j0 + 2 + 3 = c + 3 + 2 * (j0 + 1) by omega] using
          hshift.ones (j0 + 1) (by omega)
      have hcell (pos : Nat) (hpos : pos ≤ 8) :
          bitAt9 w pos = cell x (c + 2 * j0 + pos) :=
        cell_eq_bitAt9 x (c + 2 * j0) pos hpos
      have hb2 : bitAt9 w (r.seedPos + 2) = true := by
        rw [hcell (r.seedPos + 2) (by omega)]
        simpa only [a', show c + 2 * j0 + (r.seedPos + 2) = c + r.seedPos + 2 * (j0 + 1) by omega]
          using ih_one (j0 + 1) (by dsimp [j0]; omega) (by omega)
      have hb4 : bitAt9 w (r.seedPos + 4) = true := by
        rw [hcell (r.seedPos + 4) (by omega)]
        simpa only [a', show c + 2 * j0 + (r.seedPos + 4) = c + r.seedPos + 2 * (j0 + 2) by omega]
          using ih_one (j0 + 2) (by dsimp [j0]; omega) (by omega)
      have hb6 : bitAt9 w (r.seedPos + 6) = true := by
        rw [hcell (r.seedPos + 6) (by omega)]
        simpa only [a', show c + 2 * j0 + (r.seedPos + 6) = c + r.seedPos + 2 * (j0 + 3) by omega]
          using ih_one (j0 + 3) (by dsimp [j0]; omega) (by omega)
      have hno_in : ¬ (bitAt9 w (r.seedPos + 3) = true ∧ bitAt9 w (r.seedPos + 5) = true) := by
        rw [hcell (r.seedPos + 3) (by omega), hcell (r.seedPos + 5) (by omega)]
        simpa only [a',
          show c + 2 * j0 + (r.seedPos + 3) = c + r.seedPos + 2 * (j0 + 1) + 1 by omega,
          show c + 2 * j0 + (r.seedPos + 5) = c + r.seedPos + 2 * (j0 + 1) + 3 by omega]
          using ih_no (j0 + 1) (by dsimp [j0]; omega) (by omega)
      obtain ⟨hstep_one, hstep_no⟩ := comb_step_bits r hw_lt ho0 ho2 hb2 hb4 hb6 hno_in
      rw [hcell r.seedPos (by omega)] at hstep_one
      rw [hcell (r.seedPos + 1) (by omega), hcell (r.seedPos + 3) (by omega)] at hstep_no
      refine ⟨?_, ?_⟩
      · intro j hj_lo hj_hi
        if hge : k - m ≤ j then
          exact ih_one j hge hj_hi
        else
          have heq : j = j0 := by dsimp [j0]; omega
          rw [heq]
          simpa only [a', show c + r.seedPos + 2 * j0 = c + 2 * j0 + r.seedPos by omega]
            using hstep_one
      · intro j hj_lo hj_hi
        if hge : k - m ≤ j then
          exact ih_no j hge hj_hi
        else
          have heq : j = j0 := by dsimp [j0]; omega
          rw [heq]
          simpa only [a',
            show c + r.seedPos + 2 * j0 + 1 = c + 2 * j0 + (r.seedPos + 1) by omega,
            show c + r.seedPos + 2 * j0 + 3 = c + 2 * j0 + (r.seedPos + 3) by omega]
            using hstep_no
  obtain ⟨hones, hno⟩ := sweep k (Nat.le_refl k)
  refine ⟨a', ⟨hanchor', ?_, ?_⟩⟩
  · intro j hj
    exact hones j (by omega) (by omega)
  · intro j hj
    exact hno j (by omega) (by omega)

/-- A comb-anchor of parameter `k` cannot fit on an odd ring of length `n + 1 ≤ 2 * k + 5`. -/
private theorem combAnchor_not_odd (x : Row n) {a k : Nat} (h : CombAnchor x a k)
    (odd : (n + 1) % 2 = 1) (short : n + 1 ≤ 2 * k + 5) : False := by
  let m := n / 2
  have hlen : n + 1 = 2 * m + 1 := by dsimp [m]; omega
  if hm : m ≤ 2 then
    have h1 : cell x (a + 2 * (k + m + 1)) = true := h.ones (k + m + 1) (by omega)
    have h0 := cell_of_word85 x (a + 2 * k) 1 h.anchor (by decide)
    have hper := cell_add_periods x (a + 2 * k + 1) 1
    rw [Nat.one_mul, hlen, show a + 2 * k + 1 + (2 * m + 1) = a + 2 * (k + m + 1) by omega] at hper
    rw [← hper, h1] at h0
    exact Bool.noConfusion h0
  else
    have h1 : cell x (a + 2 * (k + 2 - m)) = true := h.ones (k + 2 - m) (by omega)
    have h0 := cell_of_word85 x (a + 2 * k) 5 h.anchor (by decide)
    have hper := cell_add_periods x (a + 2 * (k + 2 - m)) 1
    rw [Nat.one_mul, hlen,
      show a + 2 * (k + 2 - m) + (2 * m + 1) = a + 2 * k + 5 by omega] at hper
    rw [hper, h1] at h0
    exact Bool.noConfusion h0

def trajectory (schedule : Nat → ParityRule4) (x : Row n) : Nat → Row n
  | 0 => x
  | t + 1 => (schedule t).update (trajectory schedule x t)

private theorem combAnchor_ancestry (s : Nat → ParityRule4) (x : Row n) :
    ∀ t k a, CombAnchor (trajectory s x t) a k → ∃ a₀, CombAnchor x a₀ (k + t) := by
  intro t
  induction t with
  | zero =>
    intro k a h
    exact ⟨a, by simpa only [trajectory, Nat.add_zero] using h⟩
  | succ t ih =>
    intro k a h
    obtain ⟨a', h'⟩ := combAnchor_back (s t) (trajectory s x t) h
    obtain ⟨a₀, h₀⟩ := ih (k + 1) a' h'
    exact ⟨a₀, by simpa only [show k + 1 + t = k + (t + 1) by omega] using h₀⟩

private theorem alt6_not_short_odd (x : Row n) (i : Nat) (odd : (n + 1) % 2 = 1)
    (short : n + 1 ≤ 5) (mark : ParityRule.alternating (word x i 6)) : False := by
  have bitAt (k : Nat) (hk : k < 6) : (cell x (i + k)).toNat = word x i 6 / 2 ^ (5 - k) % 2 := by
    have slice := readWord_slice (cell x) i k 1 (5 - k)
    rw [show k + 1 + (5 - k) = 6 by omega] at slice
    simpa [word, readWord] using slice.symm
  have flip (k : Nat) (hk : k < n + 1) : cell x (i + (k + 1)) = !cell x (i + k) := by
    have u := bitAt k (by omega)
    have v := bitAt (k + 1) (by omega)
    have indices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    cases e : cell x (i + k) <;> cases f : cell x (i + (k + 1)) <;> try rfl
    all_goals
      rw [e] at u
      rw [f] at v
      rcases mark with h | h <;> rw [h] at u v <;>
        rcases indices with h | h | h | h | h <;> rw [h] at u v <;> contradiction
  have impossible := alternate_along (a := fun k => cell x (i + k)) flip
  simp [odd, seqPeriod_cell x i] at impossible

/-- Under any four-rule schedule on an odd ring of length `L = n + 1`, alternating
six-bit words cannot appear once `L ≤ max 5 (2 * t + 3)`. -/
theorem alternatingWords_vanish (s : Nat → ParityRule4) (x : Row n) (odd : (n + 1) % 2 = 1)
    (t : Nat) (long : n + 1 ≤ max 5 (2 * t + 3)) (i : Nat) :
    ¬ ParityRule.alternating (readWord (cell (trajectory s x t)) i 6) := by
  intro mark
  if hshort : n + 1 ≤ 5 then
    exact alt6_not_short_odd (trajectory s x t) i odd hshort mark
  else
    have ht_pos : 1 ≤ t := by omega
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨a₁, h₁⟩ := combAnchor_of_alt (s t') (trajectory s x t') i mark
    obtain ⟨a₀, h₀⟩ := combAnchor_ancestry s x t' 0 a₁ h₁
    rw [Nat.zero_add] at h₀
    exact combAnchor_not_odd x h₀ odd (by omega)

private theorem agrees (r : ParityRule4) (x : Row n)
    (clean : ∀ i, word x i 6 ≠ 21 ∧ word x i 6 ≠ 42) : r.update x = step x := by
  have off (i : Nat) : flux r x i = false := by
    obtain ⟨a, b⟩ := clean (i + 3 * n)
    cases r <;> simp [flux, toggle, a, b]
  apply row_ext_cell
  intro i
  simp only [cell_flux, off, Bool.xor_self, Bool.xor_false]

/-- Once `L ≤ max 5 (2 * t + 3)` on an odd ring of length `L`, the next update
agrees with the base rule under every four-rule schedule. -/
theorem agrees_after (s : Nat → ParityRule4) (x : Row n) (odd : (n + 1) % 2 = 1)
    (t : Nat) (enough : n + 1 ≤ max 5 (2 * t + 3)) :
    trajectory s x (t + 1) = step (trajectory s x t) := by
  apply agrees
  intro i
  have h := alternatingWords_vanish s x odd t enough i
  exact ⟨fun a => h (Or.inl a), fun b => h (Or.inr b)⟩

theorem scheduledParity_of_solvesParity (base : SolvesParity) (s : Nat → ParityRule4) (x : Row n)
    (odd : (n + 1) % 2 = 1) :
    ∃ t, ∀ k, trajectory s x (t + k) = uniform n (parity x) := by
  let t := n / 2
  have orbit (k : Nat) : trajectory s x (t + k) = evolve step (trajectory s x t) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, agrees_after s x odd _ (by dsimp [t]; omega), ih]
      rfl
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

/-- Constant-schedule corollary: the fourth rule `erase21` (`0xd3ffd39023a0c390d300e090d0afc390`)
solves parity on every positive odd ring whenever the base rule does. -/
theorem erase21_solvesParity_of_solvesParity (base : SolvesParity) :
    ∀ (n : Nat), (n + 1) % 2 = 1 → ∀ (row : Row n),
      ∃ t : Nat, evolve erase21.update row t = uniform n (parity row) := by
  intro n odd row
  obtain ⟨t, ht⟩ := scheduledParity_of_solvesParity base (fun _ => .erase21) row odd
  have traj (m : Nat) : trajectory (fun _ => .erase21) row m = evolve erase21.update row m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [trajectory, evolve, ih]
  exact ⟨t, by simpa only [traj, Nat.add_zero] using ht 0⟩

end ParityRule4
end RadiusThreeParity


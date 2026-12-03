import RadiusThreeParity.Rank

namespace RadiusThreeParity

/-- The sequence is invariant under advance by `period`. -/
def SeqPeriod (a : Nat → α) (period : Nat) : Prop :=
  ∀ i, a (i + period) = a i

theorem SeqPeriod.shift (h : SeqPeriod a period) (start : Nat) :
    SeqPeriod (fun i => a (start + i)) period := by
  intro i
  simpa only [Nat.add_assoc] using h (start + i)

theorem SeqPeriod.comp {a : Nat → α} (h : SeqPeriod a period) (f : α → β) :
    SeqPeriod (fun i => f (a i)) period := fun i => congrArg f (h i)

theorem SeqPeriod.add_mul (h : SeqPeriod a period) (i k : Nat) :
    a (i + k * period) = a i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]

theorem SeqPeriod.mod (h : SeqPeriod a period) (i : Nat) : a (i % period) = a i := by
  have hi := Nat.mod_add_div i period
  have add := h.add_mul (i % period) (i / period)
  rw [Nat.mul_comm, hi] at add
  exact add.symm

theorem SeqPeriod.succ_mod (h : SeqPeriod a period) (i : Nat) :
    a (i % period + 1) = a (i + 1) := by
  have index : i % period + i / period * period = i := by rw [Nat.mul_comm, Nat.mod_add_div]
  have add := h.add_mul (i % period + 1) (i / period)
  rwa [Nat.add_right_comm _ 1, index, eq_comm] at add

theorem seqPeriod_cell (row : Row n) : SeqPeriod (cell row) (n + 1) := by
  intro i
  simpa only [Nat.one_mul] using cell_add_periods row i 1

/-- A labelled walk using the edges presented by `allowed`. -/
def Along (allowed : α → α → β → Prop) (vertices : Nat → α) (labels : Nat → β)
    (length : Nat) : Prop :=
  ∀ i < length, allowed (vertices i) (vertices (i + 1)) (labels i)

theorem monotone_along {a : Nat → Nat} {l r : Nat}
    (stepLe : ∀ i < r, a i ≤ a (i + 1)) (hl : l ≤ r) : a l ≤ a r := by
  induction r with
  | zero =>
    have heq : l = 0 := by omega
    exact heq ▸ Nat.le_refl (a l)
  | succ r ih =>
    by_cases h : l = r + 1
    · subst l; exact Nat.le_refl _
    · exact Nat.le_trans (ih (fun i hi => stepLe i (by omega)) (by omega)) (stepLe r (by omega))

theorem constant_along_closed {a : Nat → Nat} {length : Nat}
    (stepLe : ∀ i < length, a i ≤ a (i + 1)) (closed : a length = a 0) :
    ∀ i ≤ length, a i = a 0 := by
  intro i hi
  have left : a 0 ≤ a i := monotone_along (fun j hj => stepLe j (by omega)) (Nat.zero_le i)
  have right := monotone_along stepLe hi
  omega

theorem alternate_along {a : Nat → Bool} {length : Nat}
    (alternate : ∀ i < length, a (i + 1) = !a i) :
    a length = if length % 2 = 1 then !a 0 else a 0 := by
  induction length with
  | zero => rfl
  | succ length ih =>
    rw [alternate length (by omega), ih (fun i hi => alternate i (by omega))]
    by_cases odd : length % 2 = 1
    · have even : (length + 1) % 2 ≠ 1 := by omega
      simp [odd, even]
    · have oddNext : (length + 1) % 2 = 1 := by omega
      simp [odd, oddNext]

/-- A certificate may discard between-level edges and edges in alternating levels. -/
structure OddPruning (allowed kept : α → α → β → Prop) where
  level : α → Nat
  color : α → Bool
  active : Nat → Prop
  ordered : ∀ {p q label}, allowed p q label → level p ≤ level q
  alternate : ∀ {p q label}, allowed p q label → level p = level q →
    ¬ active (level p) → color q = !color p
  retain : ∀ {p q label}, allowed p q label → level p = level q →
    active (level p) → kept p q label

def OddPruning.transport {allowed kept a b : α → α → β → Prop}
    (cert : OddPruning allowed kept) (hin : ∀ p q e, a p q e → allowed p q e)
    (hout : ∀ p q e, kept p q e → b p q e) : OddPruning a b where
  level := cert.level
  color := cert.color
  active := cert.active
  ordered := fun h => cert.ordered (hin _ _ _ h)
  alternate := fun h eq no => cert.alternate (hin _ _ _ h) eq no
  retain := fun h eq yes => hout _ _ _ (cert.retain (hin _ _ _ h) eq yes)

theorem OddPruning.sound {allowed kept : α → α → β → Prop}
    (cert : OddPruning allowed kept) {a : Nat → α} {b : Nat → β} {length : Nat}
    (walk : Along allowed a b length) (closed : a length = a 0) (odd : length % 2 = 1) :
    Along kept a b length := by
  have constant : ∀ i ≤ length, cert.level (a i) = cert.level (a 0) :=
    constant_along_closed (a := fun i => cert.level (a i))
      (fun i hi => cert.ordered (walk i hi)) (congrArg cert.level closed)
  have levelActive : cert.active (cert.level (a 0)) := by
    apply Classical.byContradiction
    intro inactive
    have hop (i : Nat) (hi : i < length) : cert.color (a (i + 1)) = !cert.color (a i) := by
      have hp := constant i (by omega)
      have hq := constant (i + 1) (by omega)
      exact cert.alternate (walk i hi) (hp.trans hq.symm) (hp ▸ inactive)
    have colors := alternate_along (a := fun i => cert.color (a i)) hop
    dsimp only at colors
    rw [closed, if_pos odd] at colors
    cases hcolor : cert.color (a 0) <;> simp [hcolor] at colors
  intro i hi
  have hp := constant i (by omega)
  have hq := constant (i + 1) (by omega)
  exact cert.retain (walk i hi) (hp.trans hq.symm) (hp ▸ levelActive)

/-- A certificate for traces which close only after a given change of phase. -/
structure TwistedPruning (twist : α → α) (allowed kept : α → α → β → Prop) where
  level : α → Nat
  active : Nat → Prop
  ordered : ∀ {p q label}, allowed p q label → level p ≤ level q
  supported : ∀ {p q label}, allowed p q label → level p = level (twist p) → active (level p)
  retain : ∀ {p q label}, allowed p q label → level p = level q →
    active (level p) → kept p q label

theorem TwistedPruning.sound {twist : α → α} {allowed kept : α → α → β → Prop}
    (cert : TwistedPruning twist allowed kept) {a : Nat → α} {b : Nat → β} {length : Nat}
    (walk : Along allowed a b (2 * length)) (first : a length = twist (a 0))
    (closed : a (2 * length) = a 0) (positive : 0 < length) : Along kept a b (2 * length) := by
  have constant : ∀ i ≤ 2 * length, cert.level (a i) = cert.level (a 0) :=
    constant_along_closed (a := fun i => cert.level (a i))
      (fun i hi => cert.ordered (walk i hi)) (congrArg cert.level closed)
  have ht := constant length (by omega)
  rw [first] at ht
  have levelActive := cert.supported (walk 0 (by omega)) ht.symm
  intro i hi
  have hp := constant i (by omega)
  have hq := constant (i + 1) (by omega)
  exact cert.retain (walk i hi) (hp.trans hq.symm) (hp ▸ levelActive)

end RadiusThreeParity

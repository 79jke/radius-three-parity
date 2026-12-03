import RadiusThreeParity.Recurrence

namespace RadiusThreeParity

/-- Sum the first `k` integer terms of a sequence. -/
def sumPrefix (value : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumPrefix value k + value k

theorem sumPrefix_nonneg (a : Nat → Int) (k : Nat) (h : ∀ i < k, 0 ≤ a i) :
    0 ≤ sumPrefix a k := by
  induction k with
  | zero => simp [sumPrefix]
  | succ k ih =>
    exact Int.add_nonneg (ih fun i hi => h i (by omega)) (h k (by omega))

theorem zero_of_sumPrefix_eq_zero (a : Nat → Int) (k : Nat)
    (nonneg : ∀ i < k, 0 ≤ a i) (total : sumPrefix a k = 0) : ∀ i < k, a i = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro i hi
    have prev : ∀ j < k, 0 ≤ a j := fun j hj => nonneg j (by omega)
    have hs := sumPrefix_nonneg a k prev
    have hk := nonneg k (by omega)
    rw [sumPrefix] at total
    by_cases h : i < k
    · exact ih prev (by omega) i h
    · have heq : i = k := by omega
      subst i
      omega

theorem sumPrefix_reduced (cost potential : Nat → Int) (k : Nat) :
    sumPrefix (fun i => cost i + potential i - potential (i + 1)) k =
      sumPrefix cost k + potential 0 - potential k := by
  induction k with
  | zero => simp [sumPrefix]
  | succ k ih =>
    simp only [sumPrefix, ih]
    omega

theorem sumPrefix_sub (a b : Nat → Int) (k : Nat) :
    sumPrefix (fun i => a i - b i) k = sumPrefix a k - sumPrefix b k := by
  induction k with
  | zero => simp [sumPrefix]
  | succ k ih =>
    simp only [sumPrefix, ih]
    omega

theorem sumPrefix_congr {a b : Nat → Int} {k : Nat} (h : ∀ i < k, a i = b i) :
    sumPrefix a k = sumPrefix b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumPrefix, sumPrefix, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumPrefix_add_length (a : Nat → Int) (l r : Nat) :
    sumPrefix a (l + r) = sumPrefix a l + sumPrefix (fun i => a (l + i)) r := by
  induction r with
  | zero => simp [sumPrefix]
  | succ r ih =>
    rw [Nat.add_succ]
    change sumPrefix a (l + r) + a (l + r) = _
    rw [ih, sumPrefix, Int.add_assoc]

theorem sumPrefix_neg (a : Nat → Int) (k : Nat) :
    sumPrefix (fun i => -a i) k = -sumPrefix a k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumPrefix, ih]; omega

/-- A nonnegative reduced cost has the same sum as the unreduced cost on a closed walk. -/
theorem closedWalk_cost_nonneg (cost potential : Nat → Int) (k : Nat)
    (closed : potential k = potential 0)
    (nonneg : ∀ i < k, 0 ≤ cost i + potential i - potential (i + 1)) :
    0 ≤ sumPrefix cost k := by
  have h := sumPrefix_nonneg _ _ nonneg
  rwa [sumPrefix_reduced, closed, Int.add_sub_cancel] at h

/-- If the total cost of a closed walk is zero, all its reduced costs vanish. -/
theorem closedWalk_reduced_zero (cost potential : Nat → Int) (k : Nat)
    (closed : potential k = potential 0)
    (nonneg : ∀ i < k, 0 ≤ cost i + potential i - potential (i + 1))
    (total : sumPrefix cost k = 0) : ∀ i < k, cost i + potential i - potential (i + 1) = 0 := by
  apply zero_of_sumPrefix_eq_zero _ _ nonneg
  rw [sumPrefix_reduced, closed, Int.add_sub_cancel, total]

/-- A nonincreasing rank is constant through each step of a periodic orbit. -/
theorem rank_eq_on_cycle (f : α → α) (rank : α → Int)
    (noninc : ∀ x, rank (f x) ≤ rank x) (x : α) (t : Nat)
    (positive : 0 < t) (periodic : evolve f x t = x) : rank (f x) = rank x := by
  have orbit_le (a : α) (s : Nat) : rank (evolve f a s) ≤ rank a := by
    induction s with
    | zero => exact Int.le_refl _
    | succ s ih => exact Int.le_trans (noninc _) ih
  have h := orbit_le (f x) (t - 1)
  change rank (evolve f (evolve f x 1) (t - 1)) ≤ rank (f x) at h
  rw [← evolve_add, show 1 + (t - 1) = t by omega, periodic] at h
  exact Int.le_antisymm (noninc x) h

/-- Monotonicity restricted to recurrent states suffices for equality on a cycle. -/
theorem rank_eq_of_recurrent (f : α → α) (rank : α → Int)
    (noninc : ∀ x, Recurrent f x → rank (f x) ≤ rank x) {x : α}
    (recurring : Recurrent f x) : rank (f x) = rank x := by
  have orbit_le (a : α) (ha : Recurrent f a) (s : Nat) : rank (evolve f a s) ≤ rank a := by
    induction s with
    | zero => exact Int.le_refl _
    | succ s ih => exact Int.le_trans (noninc _ (recurrent_evolve ha s)) ih
  obtain ⟨t, positive, periodic⟩ := show ∃ t, 0 < t ∧ evolve f x t = x from recurring
  have h := orbit_le (f x) (recurrent_step recurring) (t - 1)
  change rank (evolve f (evolve f x 1) (t - 1)) ≤ rank (f x) at h
  rw [← evolve_add, show 1 + (t - 1) = t by omega, periodic] at h
  exact Int.le_antisymm (noninc x recurring) h

end RadiusThreeParity

import RadiusThreeParity.Automaton

namespace RadiusThreeParity

theorem evolve_add (f : α → α) (x : α) (s t : Nat) :
    evolve f x (s + t) = evolve f (evolve f x s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ]
    exact congrArg f ih

/-- A state on a periodic orbit. -/
def Recurrent (f : α → α) (x : α) : Prop :=
  ∃ t : Nat, 0 < t ∧ evolve f x t = x

theorem recurrent_evolve {f : α → α} {x : α} (h : Recurrent f x) (s : Nat) :
    Recurrent f (evolve f x s) := by
  obtain ⟨t, positive, period⟩ := h
  refine ⟨t, positive, ?_⟩
  rw [← evolve_add, Nat.add_comm s t, evolve_add, period]

theorem recurrent_step {f : α → α} {x : α} (h : Recurrent f x) : Recurrent f (f x) :=
  recurrent_evolve h 1

theorem recurrent_predecessor {f : α → α} {x : α} (h : Recurrent f x) :
    ∃ y, Recurrent f y ∧ f y = x := by
  obtain ⟨t, positive, period⟩ := h
  refine ⟨evolve f x (t - 1), recurrent_evolve ⟨t, positive, period⟩ _, ?_⟩
  change evolve f x ((t - 1) + 1) = x
  rwa [show t - 1 + 1 = t by omega]

/-- Enumerate all binary assignments to a finite interval. -/
def assignments : (k : Nat) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 => (assignments k).flatMap fun a => [Fin.cases false a, Fin.cases true a]

theorem mem_assignments (a : Fin k → Bool) : a ∈ assignments k := by
  induction k with
  | zero =>
    have h : a = Fin.elim0 := funext fun i => i.elim0
    simp [assignments, h]
  | succ k ih =>
    let tail : Fin k → Bool := fun i => a i.succ
    have same : Fin.cases (a 0) tail = a := by
      funext i
      exact Fin.cases (by rfl) (fun _ => by rfl) i
    rw [assignments, List.mem_flatMap]
    refine ⟨tail, ih tail, ?_⟩
    rw [← same]
    cases a 0 <;> simp

private theorem length_le_of_nodup_subset [DecidableEq α] (xs ys : List α)
    (distinct : xs.Nodup) (contained : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, distinctTail⟩ := List.nodup_cons.mp distinct
    have hx : x ∈ ys := contained (List.mem_cons_self ..)
    have sub : xs ⊆ ys.erase x := by
      intro a ha
      have hne : a ≠ x := by
        intro eq
        exact fresh (eq ▸ ha)
      exact (List.mem_erase_of_ne hne).2 (contained (List.mem_cons_of_mem _ ha))
    have h := ih (ys.erase x) distinctTail sub
    have hlen := List.length_erase_of_mem hx
    have hpos := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem repeat_of_finite (values : List α) (f : Nat → α) (covers : ∀ i, f i ∈ values) :
    ∃ s t : Nat, s < t ∧ f s = f t := by
  classical
  apply Classical.byContradiction
  intro noRepeat
  let xs := List.ofFn (fun i : Fin (values.length + 1) => f i.val)
  have distinct : xs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    intro repeated
    apply noRepeat
    exact ⟨i, j, hij, by simpa only [xs, List.getElem_ofFn] using repeated⟩
  have contained : xs ⊆ values := by
    intro x h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact covers i.val
  have bound := length_le_of_nodup_subset xs values distinct contained
  simp only [xs, List.length_ofFn] at bound
  omega

/-- Every orbit of this rule on a finite ring reaches a periodic row. -/
theorem reaches_cycle (row : Row n) :
    ∃ s t : Nat, 0 < t ∧ evolve step (evolve step row s) t = evolve step row s := by
  obtain ⟨s, t, hst, heq⟩ :=
    repeat_of_finite (assignments (n + 1)) (evolve step row) (fun _ => mem_assignments _)
  refine ⟨s, t - s, by omega, ?_⟩
  rw [← evolve_add, Nat.add_sub_of_le (Nat.le_of_lt hst), ← heq]

/-- Convergence follows from exclusion of mixed periodic rows on odd rings. -/
theorem solvesParity_of_noMixedOddCycles (h : NoMixedOddCycles) : SolvesParity := by
  intro n odd row
  obtain ⟨s, t, positive, returns⟩ := reaches_cycle row
  obtain ⟨bit, hbit⟩ := h n odd (evolve step row s) t positive returns
  have bit_eq : bit = parity row := by
    calc
      bit = parity (uniform n bit) := (parity_uniform_of_odd n odd bit).symm
      _ = parity (evolve step row s) := congrArg parity hbit.symm
      _ = parity row := parity_evolve row s
  exact ⟨s, bit_eq ▸ hbit⟩

end RadiusThreeParity

import Lean
import RadiusThreeParity.Alternating
import RadiusThreeParity.FourRuleSwitching
import RadiusThreeParity.Height1
import RadiusThreeParity.Height2
import RadiusThreeParity.Height3
import RadiusThreeParity.HeightMany

namespace RadiusThreeParity

/-- The rule `0xd3ffd3902380c390d300ec90d08fc390` solves parity on every odd ring. -/
theorem radiusThreeSolvesParity : SolvesParity :=
  solvesParity_of_heightCases Height1.caseProof Height2.caseProof Height3.caseProof HeightMany.caseProof

/-- Arbitrary synchronous switching between the three radius-three tables
eventually gives the initial parity at every cell, permanently. -/
theorem scheduledRadiusThreeSolvesParity (s : Nat → ParityRule) (x : Row n)
    (odd : (n + 1) % 2 = 1) :
    ∃ t, ∀ k, ParityRule.trajectory s x (t + k) = uniform n (parity x) :=
  ParityRule.scheduledParity_of_solvesParity radiusThreeSolvesParity s x odd

/-- Arbitrary synchronous switching between all four pairwise-inequivalent
bond-toggle tables (`R0`, `R1`, `R2`, and `R3 = 0xd3ffd39023a0c390d300e090d0afc390`)
eventually gives the initial parity at every cell, permanently. -/
theorem scheduledFourRuleSolvesParity (s : Nat → ParityRule4) (x : Row n)
    (odd : (n + 1) % 2 = 1) :
    ∃ t, ∀ k, ParityRule4.trajectory s x (t + k) = uniform n (parity x) :=
  ParityRule4.scheduledParity_of_solvesParity radiusThreeSolvesParity s x odd

/-- The fourth rule `0xd3ffd39023a0c390d300e090d0afc390` (toggling only bond `21`)
solves parity on every positive odd ring. -/
theorem fourthRuleSolvesParity (n : Nat) (odd : (n + 1) % 2 = 1) (row : Row n) :
    ∃ t : Nat, evolve ParityRule4.erase21.update row t = uniform n (parity row) :=
  ParityRule4.erase21_solvesParity_of_solvesParity radiusThreeSolvesParity n odd row

end RadiusThreeParity

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound, ``Lean.ofReduceBool]
  for name in [
    ``RadiusThreeParity.radiusThreeSolvesParity,
    ``RadiusThreeParity.scheduledRadiusThreeSolvesParity,
    ``RadiusThreeParity.scheduledFourRuleSolvesParity,
    ``RadiusThreeParity.fourthRuleSolvesParity
  ] do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {name}: {unexpected.toList}"
  let kernelAllowed := [``propext, ``Quot.sound]
  for name in [
    ``RadiusThreeParity.ParityRule.inequivalent,
    ``RadiusThreeParity.ParityRule.scheduledParity_of_solvesParity,
    ``RadiusThreeParity.ParityRule4.inequivalent,
    ``RadiusThreeParity.ParityRule4.scheduledParity_of_solvesParity,
    ``RadiusThreeParity.ParityRule4.erase21_solvesParity_of_solvesParity
  ] do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !kernelAllowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "Unexpected non-kernel axioms in {name}: {unexpected.toList}"

#print axioms RadiusThreeParity.radiusThreeSolvesParity
#print axioms RadiusThreeParity.scheduledRadiusThreeSolvesParity
#print axioms RadiusThreeParity.scheduledFourRuleSolvesParity
#print axioms RadiusThreeParity.fourthRuleSolvesParity
#print axioms RadiusThreeParity.ParityRule.scheduledParity_of_solvesParity
#print axioms RadiusThreeParity.ParityRule4.scheduledParity_of_solvesParity

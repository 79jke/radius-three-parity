import Lean
import RadiusThreeParity.Alternating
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

end RadiusThreeParity

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound, ``Lean.ofReduceBool]
  for name in [``RadiusThreeParity.radiusThreeSolvesParity, ``RadiusThreeParity.scheduledRadiusThreeSolvesParity] do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {name}: {unexpected.toList}"

#print axioms RadiusThreeParity.radiusThreeSolvesParity
#print axioms RadiusThreeParity.scheduledRadiusThreeSolvesParity

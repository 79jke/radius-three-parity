import RadiusThreeParity.Drift
import RadiusThreeParity.RunData

namespace RadiusThreeParity

/-- The obligation for the four bounded height graphs. -/
def HeightCase (mode : HeightMode) : Prop :=
  ∀ {n : Nat} (orb : MovingOrbit n) (maximum : Int) (_odd : (n + 1) % 2 = 1),
    mode.validRange (2 * maximum - orb.center 0) →
    (∀ t, orb.center t = orb.center 0) →
    (∀ t i, orb.height t i ≤ maximum) →
    HeightTrace (liftHeightGraph RunData.liveGraph RunData.current mode) orb mode maximum →
    ¬ ∃ t i, orb.departs mode maximum t i

theorem noMixedOddCycles_of_heightCases (one : HeightCase (.exact 1)) (two : HeightCase (.exact 2))
    (three : HeightCase (.exact 3)) (many : HeightCase .saturated) : NoMixedOddCycles := by
  intro n odd row time positive returns
  classical
  apply Classical.byContradiction
  intro mixed
  obtain ⟨period, hperiod, recurrent⟩ := recurrent_movingStep ⟨time, positive, returns⟩
  let orb : MovingOrbit n := ⟨row, period, hperiod, recurrent⟩
  have hMixed : ∀ t bit, orb.row t ≠ uniform n bit := orb.mixed (fun bit h => mixed ⟨bit, h⟩)
  have count t : 0 < countMarkers (orb.row t) := by
    have nonneg := markers_nonneg (orb.row t)
    by_cases empty : countMarkers (orb.row t) = 0
    · obtain ⟨bit, fixed⟩ := RunData.zeroMeansUniform (orb.row t) odd (orb.recurrent t) empty
      exact False.elim (hMixed t bit fixed)
    · omega
  have chargeLaw p q e (edge : RunData.liveGraph p q e) := (RunData.currentLaw p q e edge).1
  have small p q e (edge : RunData.liveGraph p q e) := (RunData.currentLaw p q e edge).2
  have live := (RunData.invariant n odd).1
  have law t i : RunData.current (runVertex (orb.row t) i) + RunData.current (runVertex (orb.row t) (i + 1)) =
      chargeRow (orb.row t) i - chargeRow (orb.row (t + 1)) i :=
    runTrace_current (live _ (orb.recurrent t)) RunData.current chargeLaw i
  have center : ∀ t, orb.center t = orb.center 0 := orb.center_constant odd RunData.current law
  obtain ⟨t, i, upper⟩ := orb.exists_maximum odd
  let maximum := orb.height t i
  have someMarker : ∃ j, (runLabel (orb.row t) j).xMarker = true := by
    obtain ⟨j, _, marker⟩ := hasMarker_of_count_pos (orb.row t) (count t)
    exact ⟨j, marker⟩
  obtain ⟨j, atMaximum, departs, marker⟩ := orb.exists_departure odd maximum upper t i rfl someMarker
  have bounds := orb.deficit_bounds odd center maximum upper t (j + 1)
  have pos : 0 < 2 * maximum - orb.center 0 := by omega
  obtain ⟨mode, valid, cases'⟩ := HeightMode.choose (2 * maximum - orb.center 0) pos
  have lift := orb.liftHeight live odd RunData.current chargeLaw small maximum upper mode valid
  have dep : ∃ t i, orb.departs mode maximum t i :=
    ⟨t, j, (orb.departs_iff mode maximum upper t j).mpr ⟨atMaximum, marker⟩⟩
  rcases cases' with rfl | rfl | rfl | rfl
  · exact one orb maximum odd valid center upper lift dep
  · exact two orb maximum odd valid center upper lift dep
  · exact three orb maximum odd valid center upper lift dep
  · exact many orb maximum odd valid center upper lift dep

theorem solvesParity_of_heightCases (one : HeightCase (.exact 1)) (two : HeightCase (.exact 2))
    (three : HeightCase (.exact 3)) (many : HeightCase .saturated) : SolvesParity :=
  solvesParity_of_noMixedOddCycles (noMixedOddCycles_of_heightCases one two three many)

end RadiusThreeParity

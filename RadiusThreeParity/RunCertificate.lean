import RadiusThreeParity.RunCount
import RadiusThreeParity.WindowCertificate

namespace RadiusThreeParity

def RunVertex.key (v : RunVertex) : Nat := 16 * v.window + 4 * v.xState + v.yState

def runEdgeKey (p : RunVertex) (e : RunLabel) : Nat := 16 * e.word + 4 * p.xState + p.yState

def runEdgeOf (word states : Nat) : Option (RunVertex × RunVertex × RunLabel) := do
  let x := states / 4
  let y := states % 4
  let before := word / 2
  let after := word % 2 ^ 20
  let (newX, markedX) ← advanceRun x (before % 2 == 1) (word % 2 == 1)
  let (newY, markedY) ← advanceRun y (localRule (before % 128)) (localRule (word % 128))
  some (⟨before, x, y⟩, ⟨after, newX, newY⟩, ⟨word, markedX, markedY⟩)

def runCheck (allow : Nat → Bool) (p : RunVertex → RunVertex → RunLabel → Bool) : Bool :=
  allBits (fun head => !allow head || allBits (fun suffix =>
    let word := 64 * head + suffix
    if pairBool 15 allow word then
    allBits (fun s => match runEdgeOf word s with
      | none => true
      | some (before, after, label) => p before after label) 4 0
    else true) 6 0) 15 0

theorem runCheck_sound {allow : Nat → Bool} {check : RunVertex → RunVertex → RunLabel → Bool}
    (ok : runCheck allow check = true) {p q : RunVertex} {e : RunLabel}
    (edge : runGraph (fun w => allow w = true) p q e) : check p q e = true := by
  obtain ⟨bound, pair, before, after, xBound, yBound, x, y⟩ := edge
  have valid := pairBool_iff.mpr pair
  have prefixBound : e.word / 64 < 2 ^ 15 := by omega
  have prefixAllowed := pair.1 6 (by decide)
  change allow (e.word / 64 % (2 ^ 15)) = true at prefixAllowed
  rw [Nat.mod_eq_of_lt prefixBound] at prefixAllowed
  have suffixes := allBits_zero ok prefixBound
  simp only [prefixAllowed, Bool.not_true, Bool.false_or] at suffixes
  have wordOK := allBits_zero suffixes (show e.word % 64 < 2 ^ 6 from Nat.mod_lt _ (by decide))
  simp only [Nat.div_add_mod] at wordOK
  rw [if_pos valid] at wordOK
  let states := 4 * p.xState + p.yState
  have hstates : states < 2 ^ 4 := by dsimp [states]; omega
  have hdiv : states / 4 = p.xState := by dsimp [states]; omega
  have hmod : states % 4 = p.yState := by dsimp [states]; omega
  have step := allBits_zero wordOK hstates
  have value : runEdgeOf e.word states = some (p, q, e) := by
    unfold runEdgeOf
    dsimp only
    rw [hdiv, hmod, ← before, ← after, x]
    change (Option.bind _ _) = _
    simp only [Option.bind, y]
    rfl
  simpa only [value] using step

def filterRun (allow : Nat → Bool) (select : RunVertex → RunVertex → RunLabel → Bool) : RunGraph :=
  fun p q e => runGraph (fun w => allow w = true) p q e ∧ select p q e = true

def selectByKey (data : PackedTable) (p : RunVertex) (_ : RunVertex) (e : RunLabel) : Bool :=
  data.has (runEdgeKey p e)

def runOddCheck (data : WordPruneData) (before after : RunVertex → RunVertex → RunLabel → Bool)
    (p q : RunVertex) (e : RunLabel) : Bool :=
  let a := data.level p.key
  let b := data.level q.key
  if !before p q e then true else if a < b then true else if a = b then
    if WordPruneData.active a then after p q e else data.color q.key != data.color p.key
  else false

def runOddPruning (allow : Nat → Bool) (data : WordPruneData) (before after : RunVertex → RunVertex → RunLabel → Bool)
    (ok : runCheck allow (runOddCheck data before after) = true) :
    OddPruning (filterRun allow before) (filterRun allow after) := by
  have facts p q e (edge : filterRun allow before p q e) :
      let a := data.level p.key
      let b := data.level q.key
      a ≤ b ∧ (a = b →
        (WordPruneData.active a = true → after p q e = true) ∧
        (WordPruneData.active a ≠ true → data.color q.key = !data.color p.key)) := by
    have valid := runCheck_sound ok edge.1
    let a := data.level p.key
    let b := data.level q.key
    change (if !before p q e then true else if a < b then true else if a = b then
      if WordPruneData.active a then after p q e else data.color q.key != data.color p.key
      else false) = true at valid
    simp only [edge.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at valid
    change a ≤ b ∧ (a = b → _)
    by_cases lt : a < b
    · exact ⟨Nat.le_of_lt lt, fun eq => False.elim (Nat.ne_of_lt lt eq)⟩
    by_cases eq : a = b
    · rw [if_neg lt, if_pos eq] at valid
      refine ⟨Nat.le_of_eq eq, fun _ => ⟨?_, ?_⟩⟩
      · intro active
        rwa [if_pos active] at valid
      · intro inactive
        rw [if_neg inactive] at valid
        cases hq : data.color q.key <;> cases hp : data.color p.key <;> simp_all
    · simp [lt, eq] at valid
  exact {
    level := fun p => data.level p.key
    color := fun p => data.color p.key
    active := fun level => WordPruneData.active level = true
    ordered := fun edge => (facts _ _ _ edge).1
    alternate := fun edge same no => ((facts _ _ _ edge).2 same).2 no
    retain := fun edge same active => ⟨edge.1, ((facts _ _ _ edge).2 same).1 active⟩
  }

def runRankCheck (cost : RunCost) (pot : RunVertex → Int) (before after : RunVertex → RunVertex → RunLabel → Bool)
    (p q : RunVertex) (e : RunLabel) : Bool :=
  let weight := cost p q e + pot p - pot q
  !before p q e || (decide (0 ≤ weight) && (decide (weight ≠ 0) || after p q e))

theorem runRankCheck_sound (allow : Nat → Bool) (cost : RunCost) (pot : RunVertex → Int)
    (before after : RunVertex → RunVertex → RunLabel → Bool)
    (ok : runCheck allow (runRankCheck cost pot before after) = true) :
    ∀ p q e, filterRun allow before p q e → 0 ≤ cost p q e + pot p - pot q ∧
      (cost p q e + pot p - pot q = 0 → filterRun allow after p q e) := by
  intro p q e edge
  have checked := runCheck_sound ok edge.1
  simp [runRankCheck, edge.2] at checked
  exact ⟨checked.1, fun eq => ⟨edge.1, checked.2.resolve_left (fun ne => ne eq)⟩⟩

def markerCurrentCheck (current : RunVertex → Int) (before : RunVertex → RunVertex → RunLabel → Bool)
    (p q : RunVertex) (e : RunLabel) : Bool :=
  !before p q e ||
    decide (current p + current q = markerCharge e.xMarker e.word - markerCharge e.yMarker (outputWord e.word 15)) &&
    decide (-2 ≤ current p ∧ current p ≤ 2) && decide (-2 ≤ current q ∧ current q ≤ 2)

theorem markerCurrentCheck_sound (allow : Nat → Bool) (current : RunVertex → Int)
    (before : RunVertex → RunVertex → RunLabel → Bool)
    (ok : runCheck allow (markerCurrentCheck current before) = true) :
    ∀ p q e, filterRun allow before p q e →
      (current p + current q = markerCharge e.xMarker e.word - markerCharge e.yMarker (outputWord e.word 15)) ∧
      (-2 ≤ current p ∧ current p ≤ 2) ∧ (-2 ≤ current q ∧ current q ≤ 2) := by
  intro p q e edge
  have checked := runCheck_sound ok edge.1
  simp only [markerCurrentCheck, edge.2, Bool.not_true, Bool.false_or, Bool.and_eq_true_iff,
    decide_eq_true_eq] at checked
  exact ⟨checked.1.1, checked.1.2, checked.2⟩

end RadiusThreeParity

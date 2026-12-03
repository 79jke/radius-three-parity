import RadiusThreeParity.Runs
import RadiusThreeParity.WindowReduction

namespace RadiusThreeParity

/-- The de Bruijn vertex together with both run scanners. -/
structure RunVertex where
  window : Nat
  xState : Nat
  yState : Nat
  deriving DecidableEq, Repr

/-- An input window and the marker events at its rightmost site. -/
structure RunLabel where
  word : Nat
  xMarker : Bool
  yMarker : Bool
  deriving DecidableEq, Repr

abbrev RunGraph := RunVertex → RunVertex → RunLabel → Prop

noncomputable def runVertex (row : Row n) (i : Nat) : RunVertex :=
  ⟨readWord (cell row) i 20, scanner row (i + 19), scanner (movingStep row) (i + 19)⟩

noncomputable def runLabel (row : Row n) (i : Nat) : RunLabel :=
  ⟨readWord (cell row) i 21, endsOddZero row (i + 19), endsOddZero (movingStep row) (i + 19)⟩

def RunTrace (graph : RunGraph) (row : Row n) : Prop :=
  ∀ i, graph (runVertex row i) (runVertex row (i + 1)) (runLabel row i)

def RecurrentRunTrace (graph : RunGraph) (n : Nat) : Prop :=
  ∀ row : Row n, Recurrent movingStep row → RunTrace graph row

theorem scanner_period (row : Row n) : SeqPeriod (scanner row) (n + 1) :=
  (runLength_period row).comp runClass

theorem endsOddZero_period (row : Row n) : SeqPeriod (endsOddZero row) (n + 1) := by
  intro i
  unfold endsOddZero
  rw [runLength_period row i, seqPeriod_cell row i, Nat.add_right_comm i (n + 1) 1,
    seqPeriod_cell row (i + 1)]

theorem runVertex_period (row : Row n) : SeqPeriod (runVertex row) (n + 1) := by
  intro i
  unfold runVertex
  have hw : readWord (cell row) (i + (n + 1)) 20 = readWord (cell row) i 20 :=
    seqPeriod_readWord (seqPeriod_cell row) 20 i
  rw [hw, Nat.add_right_comm i (n + 1) 19,
    scanner_period row (i + 19), scanner_period (movingStep row) (i + 19)]

theorem runLabel_period (row : Row n) : SeqPeriod (runLabel row) (n + 1) := by
  intro i
  unfold runLabel
  have hw : readWord (cell row) (i + (n + 1)) 21 = readWord (cell row) i 21 :=
    seqPeriod_readWord (seqPeriod_cell row) 21 i
  rw [hw, Nat.add_right_comm i (n + 1) 19,
    endsOddZero_period row (i + 19), endsOddZero_period (movingStep row) (i + 19)]

theorem RunTrace.prune {allowed kept : RunGraph} {row : Row n}
    (h : RunTrace allowed row) (odd : (n + 1) % 2 = 1) (cert : OddPruning allowed kept) :
    RunTrace kept row := by
  have closed : runVertex row (n + 1) = runVertex row 0 := by
    simpa only [Nat.zero_add] using runVertex_period row 0
  have pruned := cert.sound (fun i _ => h i) closed odd
  intro i
  have atMod := pruned (i % (n + 1)) (Nat.mod_lt i (Nat.zero_lt_succ n))
  rwa [(runVertex_period row).mod, (runVertex_period row).succ_mod, (runLabel_period row).mod] at atMod

def runGraph (allow : Nat → Prop) : RunGraph := fun p q e =>
  e.word < 2 ^ 21 ∧ WordPair 15 allow e.word ∧
  p.window = e.word / 2 ∧ q.window = e.word % 2 ^ 20 ∧
  p.xState < 4 ∧ p.yState < 4 ∧
  advanceRun p.xState (p.window % 2 == 1) (e.word % 2 == 1) = some (q.xState, e.xMarker) ∧
  advanceRun p.yState (localRule (p.window % 128)) (localRule (e.word % 128)) =
    some (q.yState, e.yMarker)

private theorem lastBit_eq (a : Nat → Bool) (i k : Nat) :
    (readWord a i (k + 1) % 2 == 1) = a (i + k) := by
  rw [readWord_last]
  cases a (i + k) <;> rfl

private theorem lastRule_eq (row : Row n) (i k : Nat) :
    localRule (readWord (cell row) i (k + 7) % 128) = cell (movingStep row) (i + (k + 6)) := by
  rw [show (128 : Nat) = 2 ^ 7 by decide, readWord_shift_to_end, ← Nat.add_assoc i k 6]
  exact (movingStep_fromLeft row (i + k)).symm

theorem runGraph_trace {allow : Nat → Prop} (localWindows : WindowInvariant n 15 allow) :
    RecurrentRunTrace (runGraph allow) n := by
  intro row hr i
  have x := advanceRun_scanner row (i + 19)
  have y := advanceRun_scanner (movingStep row) (i + 19)
  have next : i + 1 + 19 = (i + 19) + 1 := by omega
  refine ⟨readWord_lt .., localWindows.pair row (recurrent_of_movingStep hr) i,
    (readWord_source (cell row) i 20).symm, (readWord_target (cell row) i 20).symm,
    runClass_lt _, runClass_lt _, ?_, ?_⟩
  · simp only [runLabel, runVertex, lastBit_eq, next]
    exact x
  · simp only [runLabel, runVertex, lastRule_eq row i 13, lastRule_eq row i 14, next]
    exact y

def markerSign (word : Nat) : Int := if [13, 77, 109].contains (word % 128) then -1 else 1

def markerCharge (present : Bool) (word : Nat) : Int := if present then markerSign word else 0

noncomputable def chargeRow (row : Row n) (i : Nat) : Int :=
  markerCharge (endsOddZero row (i + 19)) (readWord (cell row) i 21)

theorem chargeRow_period (row : Row n) : SeqPeriod (chargeRow row) (n + 1) := by
  intro i
  unfold chargeRow
  have hw : readWord (cell row) (i + (n + 1)) 21 = readWord (cell row) i 21 :=
    seqPeriod_readWord (seqPeriod_cell row) 21 i
  rw [hw, Nat.add_right_comm i (n + 1) 19,
    endsOddZero_period row (i + 19)]

theorem chargeRow_eq (row : Row n) (i : Nat) :
    chargeRow (movingStep row) i = markerCharge (runLabel row i).yMarker
      (outputWord (runLabel row i).word 15) := by
  unfold chargeRow runLabel
  dsimp only
  unfold markerCharge markerSign
  have x : readWord (cell (movingStep row)) i 21 % 128 = readWord (cell (movingStep row)) (i + 14) 7 :=
    readWord_shift_to_end (cell (movingStep row)) i 14 7
  have y : readWord (cell (movingStep row)) (i + 6) 15 % 128 =
      readWord (cell (movingStep row)) (i + 6 + 8) 7 :=
    readWord_shift_to_end (cell (movingStep row)) (i + 6) 8 7
  rw [outputWord_movingStep]
  rw [x, y, Nat.add_assoc]

/-- The signed marker current gives the height transport law along actual rows. -/
theorem runTrace_current {graph : RunGraph} {row : Row n} (trace : RunTrace graph row)
    (current : RunVertex → Int) (checked : ∀ p q e, graph p q e →
      current p + current q = markerCharge e.xMarker e.word - markerCharge e.yMarker (outputWord e.word 15)) :
    ∀ i, current (runVertex row i) + current (runVertex row (i + 1)) =
      chargeRow row i - chargeRow (movingStep row) i := by
  intro i
  rw [chargeRow_eq]
  exact checked _ _ _ (trace i)

noncomputable def countMarkers (row : Row n) : Int :=
  sumPrefix (fun i => Int.ofNat (runLabel row i).xMarker.toNat) (n + 1)

theorem markers_nonneg (row : Row n) : 0 ≤ countMarkers row :=
  sumPrefix_nonneg _ _ (fun i _ => Int.ofNat_nonneg (runLabel row i).xMarker.toNat)

theorem hasMarker_of_count_pos (row : Row n) (h : 0 < countMarkers row) :
    ∃ i < n + 1, (runLabel row i).xMarker = true := by
  apply Classical.byContradiction
  intro none
  have each i (hi : i < n + 1) : (runLabel row i).xMarker = false :=
    Bool.eq_false_iff.mpr (fun ht => none ⟨i, hi, ht⟩)
  have sumZero := sumPrefix_congr (a := fun i => Int.ofNat (runLabel row i).xMarker.toNat)
    (b := fun _ => 0) (k := n + 1) (fun i hi => by dsimp only; rw [each i hi]; rfl)
  change 0 < sumPrefix (fun i => Int.ofNat (runLabel row i).xMarker.toNat) (n + 1) at h
  have zero (k : Nat) : sumPrefix (fun _ => 0) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [sumPrefix, ih, Int.add_zero]
  have equal : countMarkers row = 0 := sumZero.trans (zero _)
  exact (Int.ne_of_gt h) equal

end RadiusThreeParity

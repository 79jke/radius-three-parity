import RadiusThreeParity.WindowReduction

namespace RadiusThreeParity

/-- A table of fixed-width natural numbers, packed into natural-number blocks. -/
structure PackedTable where
  bits : Nat
  perBlock : Nat
  blocks : Array Nat

def PackedTable.ofSparse (bits perBlock size : Nat) (blocks : Array (Nat × Nat)) : PackedTable :=
  ⟨bits, perBlock, blocks.foldl (fun acc (i, word) => acc.set! i word) (Array.replicate size 0)⟩

def readHex (s : String) : Nat :=
  s.foldl (fun value c => 16 * value + if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10) 0

/-- Each comma-separated entry contains a hexadecimal block index and value. -/
def PackedTable.ofEncoded (bits perBlock size : Nat) (encoded : String) : PackedTable :=
  ⟨bits, perBlock, (encoded.splitOn ",").foldl (fun acc entry =>
    match entry.splitOn ":" with
    | [i, word] => acc.set! (readHex i) (readHex word)
    | _ => acc) (Array.replicate size 0)⟩

def PackedTable.get (table : PackedTable) (i : Nat) : Nat :=
  let block := (table.blocks[i / table.perBlock]?).getD 0
  (block >>> (table.bits * (i % table.perBlock))) % (1 <<< table.bits)

def PackedTable.has (table : PackedTable) (i : Nat) : Bool := table.get i != 0

/-- A balanced exhaustive check on a power-of-two interval. -/
def allBits (p : Nat → Bool) : Nat → Nat → Bool
  | 0, start => p start
  | bits + 1, start => allBits p bits start && allBits p bits (start + 2 ^ bits)

theorem allBits_sound {p : Nat → Bool} {bits start : Nat}
    (ok : allBits p bits start = true) (i : Nat) (hi : i < 2 ^ bits) : p (start + i) = true := by
  induction bits generalizing start i with
  | zero =>
    have eq : i = 0 := by simpa using hi
    simpa only [eq, Nat.add_zero] using ok
  | succ bits ih =>
    obtain ⟨lo, up⟩ := Bool.and_eq_true_iff.mp ok
    by_cases low : i < 2 ^ bits
    · exact ih lo i low
    · have bound : i - 2 ^ bits < 2 ^ bits := by rw [Nat.pow_succ] at hi; omega
      have high := ih up (i - 2 ^ bits) bound
      rwa [show start + 2 ^ bits + (i - 2 ^ bits) = start + i by omega] at high

theorem allBits_zero {p : Nat → Bool} {bits : Nat}
    (ok : allBits p bits 0 = true) {word : Nat} (h : word < 2 ^ bits) : p word = true := by
  simpa only [Nat.zero_add] using allBits_sound ok word h

def liftBool (before after : Nat) (allow : Nat → Bool) (word : Nat) : Bool :=
  (List.range (after - before + 1)).all (fun shift => allow (word / 2 ^ shift % 2 ^ before))

theorem liftBool_iff {before after word : Nat} {allow : Nat → Bool} :
    liftBool before after allow word = true ↔ WordLift before after (fun w => allow w = true) word := by
  simp only [liftBool, List.all_eq_true, List.mem_range, WordLift, Nat.lt_succ_iff]

def pairBool (m : Nat) (allow : Nat → Bool) (word : Nat) : Bool :=
  liftBool m (m + 6) allow word && allow (outputWord word m)

theorem pairBool_iff {m word : Nat} {allow : Nat → Bool} :
    pairBool m allow word = true ↔ WordPair m (fun w => allow w = true) word := by
  simp only [pairBool, Bool.and_eq_true, liftBool_iff, WordPair]

/-- A witness of the graph levels and the two-colouring of the even levels. -/
structure WordPruneData where
  labels : PackedTable

def WordPruneData.level (cert : WordPruneData) (i : Nat) : Nat := cert.labels.get i / 2
def WordPruneData.color (cert : WordPruneData) (i : Nat) : Bool := cert.labels.get i % 2 == 1
def WordPruneData.active (level : Nat) : Bool := level % 2 == 1

def pruneCheck (k : Nat) (data : WordPruneData) (allow kept : Nat → Bool) (word : Nat) : Bool :=
  if !allow word then true else
    let p := word / 2
    let q := word % 2 ^ k
    let l := data.level p
    let m := data.level q
    if l < m then true else if l = m then
      if WordPruneData.active l then kept word else data.color q != data.color p
    else false

def pruneCheck_sound (k : Nat) (data : WordPruneData) (allow kept : Nat → Bool)
    (ok : allBits (pruneCheck k data allow kept) (k + 1) 0 = true) :
    OddPruning (WordEdge k (fun w => allow w = true)) (WordEdge k (fun w => kept w = true)) := by
  apply wordPruning k _ _ data.level data.color (fun l => WordPruneData.active l = true)
  intro w bound allowed
  let p := w / 2
  let q := w % 2 ^ k
  let l := data.level p
  let m := data.level q
  have h := allBits_zero ok bound
  have h' : (if l < m then true else if l = m then
      if WordPruneData.active l then kept w else data.color q != data.color p else false) = true := by
    simpa only [pruneCheck, allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h
  change l ≤ m ∧ (l = m → _) 
  by_cases lt : l < m
  · exact ⟨Nat.le_of_lt lt, fun eq => False.elim (Nat.ne_of_lt lt eq)⟩
  by_cases same : l = m
  · rw [if_neg lt, if_pos same] at h'
    refine ⟨Nat.le_of_eq same, fun _ => ⟨?_, ?_⟩⟩
    · intro inactive
      have colors : (data.color q != data.color p) = true := by rwa [if_neg inactive] at h'
      cases hp : data.color p <;> cases hq : data.color q <;> simp_all
    · intro act
      rwa [if_pos act] at h'
  · simp [lt, same] at h'

theorem WindowInvariant.ofBoolImp {width n : Nat} {a b : Nat → Bool}
    (h : WindowInvariant n width (fun w => a w = true))
    (check : allBits (fun w => !a w || b w) width 0 = true) :
    WindowInvariant n width (fun w => b w = true) := by
  intro row hr i
  have hcheck := allBits_zero check (readWord_lt (cell row) i width)
  simpa only [h row hr i, Bool.not_true, Bool.false_or] using hcheck

def rankCheck (m : Nat) (weight potential : Nat → Int) (before after : Nat → Bool) (w : Nat) : Bool :=
  let c := windowReduced m weight potential w
  !before w || (decide (0 ≤ c) && (decide (c ≠ 0) || after w))

theorem WindowInvariant.rankCheck {n m : Nat} {before after : Nat → Bool}
    (h : WindowInvariant n (m + 6) (fun w => before w = true)) (weight potential : Nat → Int)
    (ok : allBits (rankCheck m weight potential before after) (m + 6) 0 = true) :
    WindowInvariant n (m + 6) (fun w => after w = true) := by
  have parts (w : Nat) (bound : w < 2 ^ (m + 6)) (allowed : before w = true) :
      0 ≤ windowReduced m weight potential w ∧ (windowReduced m weight potential w = 0 → after w = true) := by
    have check := allBits_zero ok bound
    simp [RadiusThreeParity.rankCheck, allowed] at check
    exact ⟨check.1, fun eq => check.2.resolve_left (fun ne => ne eq)⟩
  have restrict := h.rank weight potential (fun w bw hw => (parts w bw hw).1)
  intro row hr i
  obtain ⟨hw, zero⟩ := restrict row hr i
  exact (parts _ (readWord_lt ..) hw).2 zero

/-- Check one closure pass on a paired-row graph. -/
def pairClosureCheck (m : Nat) (cert : WordPruneData) (before inWords outWords : Nat → Bool)
    (w : Nat) : Bool :=
  pruneCheck (m + 5) cert (pairBool m before)
    (fun v => inWords (v % 2 ^ m) && outWords (outputWord v m)) w

theorem WindowInvariant.closeCheck {n m : Nat} {before after inWords outWords : Nat → Bool}
    (h : WindowInvariant n m (fun w => before w = true)) (odd : (n + 1) % 2 = 1)
    (data : WordPruneData) (cert : allBits (pairClosureCheck m data before inWords outWords) (m + 6) 0 = true)
    (merge : allBits (fun w => !(inWords w && outWords w) || after w) m 0 = true) :
    WindowInvariant n m (fun w => after w = true) := by
  have pairs : WindowInvariant n (m + 6) (fun w => pairBool m before w = true) :=
    fun row hr i => pairBool_iff.mpr (h.pair row hr i)
  let paired (w : Nat) : Prop := (inWords (w % 2 ^ m) && outWords (outputWord w m)) = true
  have pruned : WindowInvariant n (m + 6) paired :=
    pairs.prune odd (pruneCheck_sound (m + 5) data _ _ cert)
  have projected : WindowInvariant n m (fun w => (inWords w && outWords w) = true) := by
    refine WindowInvariant.projectPair pruned ?_
    intro w ⟨x, _, hx, ex⟩ ⟨y, _, hy, ey⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨ex ▸ (Bool.and_eq_true_iff.mp hx).1, ey ▸ (Bool.and_eq_true_iff.mp hy).2⟩
  exact projected.ofBoolImp merge

end RadiusThreeParity

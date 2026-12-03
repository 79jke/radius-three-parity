import RadiusThreeParity.HeightPairCertificate

namespace RadiusThreeParity

/-- Construct a candidate certificate by Kosaraju's algorithm.
    The edge checker establishes the properties used by the proof. -/
def componentLevels (edges : Array (Nat × Nat)) (twist : Nat → Nat) : Std.HashMap Nat Nat :=
  runST fun σ => do
    let mut index : Std.HashMap Nat Nat := {}
    let mut keys : Array Nat := #[]
    for (p, q) in edges do
      if !index.contains p then
        index := index.insert p keys.size
        keys := keys.push p
      if !index.contains q then
        index := index.insert q keys.size
        keys := keys.push q
    let size := keys.size
    let forward ← ST.mkRef (σ := σ) (Array.replicate size (#[] : Array Nat))
    let reverse ← ST.mkRef (σ := σ) (Array.replicate size (#[] : Array Nat))
    for (p, q) in edges do
      let u := index[p]!
      let v := index[q]!
      forward.modify (fun a => a.modify u (·.push v))
      reverse.modify (fun a => a.modify v (·.push u))
    let outgoing ← forward.get
    let incoming ← reverse.get
    let visited ← ST.mkRef (σ := σ) (Array.replicate size false)
    let finish ← ST.mkRef (σ := σ) (#[] : Array Nat)
    for start in [:size] do
      if (← visited.get)[start]! then continue
      visited.modify (·.set! start true)
      let stack ← ST.mkRef (σ := σ) #[(start, 0)]
      for _ in [:size + edges.size] do
        match (← stack.get).back? with
        | none => break
        | some (node, offset) =>
          match outgoing[node]![offset]? with
          | none =>
            finish.modify (·.push node)
            stack.modify (·.pop)
          | some child =>
            stack.modify fun a => a.set! (a.size - 1) (node, offset + 1)
            if !(← visited.get)[child]! then
              visited.modify (·.set! child true)
              stack.modify (·.push (child, 0))
    let order ← finish.get
    let component ← ST.mkRef (σ := σ) (Array.replicate size size)
    let mut count := 0
    for i in [:order.size] do
      let start := order[order.size - 1 - i]!
      if (← component.get)[start]! != size then continue
      component.modify (·.set! start count)
      let queue ← ST.mkRef (σ := σ) #[start]
      for j in [:size] do
        match (← queue.get)[j]? with
        | none => break
        | some node =>
          for previous in incoming[node]! do
            if (← component.get)[previous]! == size then
              component.modify (·.set! previous count)
              queue.modify (·.push previous)
      count := count + 1
    let groups ← component.get
    let active ← ST.mkRef (σ := σ) (Array.replicate count false)
    for p in [:size] do
      if let some q := index[twist keys[p]!]? then
        if groups[p]! == groups[q]! then
          active.modify (·.set! groups[p]! true)
    let supported ← active.get
    let mut levels : Std.HashMap Nat Nat := {}
    for p in [:size] do
      let group := groups[p]!
      levels := levels.insert keys[p]! (2 * group + supported[group]!.toNat)
    return levels

def computeHeightLevels (classes : Nat) (catalog : HeightCatalog) : Std.HashMap Nat Nat :=
  let edges := catalog.map fun key =>
    let (p, q, _) := decodeHeightEdge classes key
    (p.key classes, q.key classes)
  componentLevels edges (fun key => ((HeightVertex.decode classes key).reflect classes).key classes)

private def pairedKey (classes : Nat) (p q : HeightVertex) : Nat :=
  p.key classes * heightVertexBase classes + q.key classes

private def computePairArcs (classes : Nat) (catalog : HeightCatalog) (index : CatalogIndex) : Array (Nat × Nat) :=
  catalog.foldl (fun out key =>
    let (p, q, e) := decodeHeightEdge classes key
    (index.get (pairOutputKey classes p e)).foldl (fun acc key' =>
      let (p', q', _) := decodeHeightEdge classes key'
      acc.push (pairedKey classes p p', pairedKey classes q q')) out) #[]

def computePairLevels (classes : Nat) (catalog : HeightCatalog) (index : CatalogIndex) : Std.HashMap Nat Nat :=
  let base := heightVertexBase classes
  componentLevels (computePairArcs classes catalog index) (fun key => pairedKey classes
    ((HeightVertex.decode classes (key / base)).reflect classes)
    ((HeightVertex.decode classes (key % base)).reflect classes))

def lookupPairLevel (classes : Nat) (levels : Std.HashMap Nat Nat) : HeightVertex × HeightVertex → Nat :=
  fun p => levels[pairedKey classes p.1 p.2]?.getD 1

end RadiusThreeParity

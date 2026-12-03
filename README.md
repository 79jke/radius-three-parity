# A Radius-Three Solution to the Cellular Automaton Parity Problem

[![Verify Lean proof](https://github.com/79jke/radius-three-parity/actions/workflows/verify.yml/badge.svg?branch=main&event=push)](https://github.com/79jke/radius-three-parity/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24796615.svg)](https://doi.org/10.5281/zenodo.24796615)

**[Read the mathematical manuscript (PDF)](paper/manuscript.pdf)** — a preprint accompanying the Lean formalization.

## Main result

There is a binary cellular automaton with a seven-cell neighborhood (radius three) that solves parity on every ring of positive odd length. Starting from any initial configuration, all cells update synchronously with periodic boundary conditions. After finitely many steps the ring is all ones if the initial number of ones was odd, and all zeros if it was even. Both homogeneous configurations are fixed points.

The formalization also gives three radius-three rules with a common convergence property. At each time step one may choose any of the three rules for the entire ring, and the same conclusion holds. [Switching theorem and rule tables](RadiusThreeParity/Alternating.lean).

## Significance

Betel, de Oliveira and Flocchini left the seven-cell case open [1]. Nenca, Wolnik and De Baets proved that six consecutive cells cannot suffice [2]. A corrected nine-cell solution has a published proof [3]. Bołt and coauthors reported seven-cell candidates tested on all odd lengths through 31 and identified the missing proof for arbitrary lengths [4].

To the best of my knowledge, this construction resolves the seven-cell case. Together with the published six-cell impossibility theorem, it establishes seven as the minimum width of a contiguous neighborhood for a synchronous one-dimensional binary rule in this model. The Lean theorem establishes sufficiency. The lower bound comes from [2].

## Construction

Let `R = 0xd3ffd3902380c390d300ec90d08fc390`. At site $i$, read the old cells from $i-3$ to $i+3$ in that order, reducing every site index modulo the ring length. Interpret the resulting seven bits as an unsigned binary integer $w$, with the leftmost cell as the most significant bit. The new value at $i$ is bit $w$ of $R$, numbering from zero at the least significant bit. Thus `0000000` reads bit 0 and `1111111` reads bit 127. This convention also covers rings shorter than seven cells. [Lean definitions](RadiusThreeParity/Automaton.lean).

## Formal verification

The main theorem is `RadiusThreeParity.radiusThreeSolvesParity`. Its statement and the definition it uses are reproduced below, inside the namespace `RadiusThreeParity`. [Theorem](RadiusThreeParity/Theorem.lean) · [Definitions](RadiusThreeParity/Automaton.lean).

```lean
def SolvesParity : Prop :=
  ∀ (n : Nat), (n + 1) % 2 = 1 → ∀ (row : Row n),
    ∃ t : Nat, evolve step row t = uniform n (parity row)

theorem radiusThreeSolvesParity : SolvesParity
```

`Row n` is a binary configuration on `n + 1` sites. The oddness hypothesis selects precisely the positive odd lengths. The conclusion says that iterating the specified rule reaches the constant row whose bit is the XOR of the initial row. The lemma `step_uniform` then makes convergence permanent.

The proof shows that updates preserve parity and excludes every periodic orbit containing both symbols. Every trajectory on a finite ring eventually repeats. To exclude mixed cycles for arbitrary lengths, the proof maps their overlapping local windows into finite graphs and checks certificates on those graphs. [Recurrence](RadiusThreeParity/Recurrence.lean) · [Certificate argument](RadiusThreeParity/Convergence.lean).

The four transitive axioms reported by Lean for the main theorem are `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`. The last is used by `native_decide` for exact finite checks and places Lean’s native compiler and evaluation of those checks in the trusted base. The build audits the axiom dependencies of both convergence theorems.

## Reproduction

From a clean checkout, with the Lean version manager Elan and a working C toolchain installed, run

```sh
elan toolchain install leanprover/lean4:v4.19.0
lake build
```

The project pins Lean 4.19.0 and has no external Lake packages. To inspect the axiom dependencies after the build, run

```sh
lake env lean -DwarningAsError=true RadiusThreeParity/Theorem.lean
```

This rechecks the final declarations and prints the axioms for each theorem. [Elan installation](https://github.com/leanprover/elan#installation).

## Authorship and AI assistance

Nikolay Zaid Kudriavtsev directed this work and is the author of the research artifact. OpenAI Codex was used to discover the construction, develop the mathematical proof and its finite certificates, and write the Lean formalization.

## References

1. H. Betel, P. P. B. de Oliveira and P. Flocchini. “Solving the parity problem in one-dimensional cellular automata.” *Natural Computing* **12**, 323–337 (2013). [DOI](https://doi.org/10.1007/s11047-013-9374-9).
2. A. Nenca, B. Wolnik and B. De Baets. “No six-cell neighborhood cellular automaton solves the parity problem.” *Theoretical Computer Science* **1021**, 114923 (2024). [DOI](https://doi.org/10.1016/j.tcs.2024.114923).
3. B. Wolnik, A. Nenca, P. P. Balbi and B. De Baets. “Cellular automata can really solve the parity problem.” *Natural Computing* **25**, article 27 (2026). [DOI](https://doi.org/10.1007/s11047-026-10083-8).
4. W. Bołt et al. “A decade of research at the Gdansk School of Cellular Automata.” *The European Physical Journal Special Topics* **235**, 8817–8827 (2026), §4. [DOI](https://doi.org/10.1140/epjs/s11734-026-02501-w).

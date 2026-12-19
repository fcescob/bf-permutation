# Berge–Fulkerson covers of cycle-permutation graphs

[Read the proof (PDF)](proof.pdf) · [Lean theorems](BF.lean) · [Graph construction](BF/Graph.lean)

Join two disjoint cycles of length $n\ge 3$ by an arbitrary perfect matching of spokes. Six perfect matchings cover each edge exactly twice. When $n$ is odd, two of the six can each use a single spoke, with the second spoke **1, 3, 5 or 7** steps ahead of the first on a chosen rim, at distance less than $n$.

This is the cycle-permutation case of Berge–Fulkerson. It does not prescribe the all-spoke matching or settle the conjecture for all bridgeless cubic graphs.

## Check the Lean proof

With Lean and Mathlib pinned to 4.36.0, run from the repository root:

```sh
lake exe cache get
lake build BF
printf 'import BF\n#check BF.bergeFulkerson\n#print axioms BF.bergeFulkerson\n#print axioms BF.oddCover\n#print axioms BF.bergeFulkerson_of_iso\n' | lake env lean --stdin
```

The public theorems use Mathlib's `SimpleGraph`, `cycleGraph`, `Subgraph.IsPerfectMatching` and the [Formal Conjectures cover predicate](https://github.com/google-deepmind/formal-conjectures/blob/c21cc968d1954a9062fcfd7b5ffdb8869b164392/FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean). [BF/Official.lean](BF/Official.lean) extracts `BergeFulkersonConjecture.IsPerfectMatchingCover` verbatim in its original namespace under [Apache 2.0](LICENSE.formal-conjectures). It does not import the open conjecture.

- `BF.bergeFulkerson` produces a family of six subgraphs for every admissible length and spoke permutation.
- `BF.oddCover` proves the single-spoke conclusion for that same family.
- `BF.bergeFulkerson_of_iso` transports the result to any graph isomorphic to such a graph.

The expected axiom list is `propext`, `Classical.choice`, `Quot.sound` only. The finite argument uses kernel reduction (`decide +kernel`). Python is not part of the proof checker.

## What the kernel checks

The [certificate](BF/Certificate.lean) contains packed windows in both orientations, possible overlaps and hints for ruling out transitions. The [verifier](BF/Slide.lean) accounts for every possible extension. A discarded transition must violate the order constraints, contradict a specific set of failed corner tests, or strictly increase a potential that never decreases. A closed walk cannot increase that potential. The surviving windows give the inequalities used in the [global contradiction](BF/Global.lean).

The build uses the checked-in certificate. To regenerate it, run `python3 -B checker/certificate.py` and rebuild. The generator is untrusted: a missing case or invalid witness cannot establish the result.

## Reproduce the paper

```sh
python3 -B checker/check_windows.py
typst compile paper.typ proof.pdf
```

The standalone Python checker uses only the standard library. It normalizes the orientation, tests 2,372 candidates, and checks that all 121 surviving length-eleven states restrict to `(0123;3332)`. The [paper source](paper.typ) uses Typst's bundled fonts and draws the figures directly.

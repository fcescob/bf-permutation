# Berge–Fulkerson covers of cycle-permutation graphs

[Read the proof (PDF)](proof.pdf) · [Lean theorems](BF.lean) · [Graph definitions](BF/Matchings.lean)

Join two disjoint cycles of length $n\ge 3$ by an arbitrary perfect matching of spokes. Six perfect matchings cover each edge exactly twice. When $n$ is odd, two of the six can each use a single spoke, with the second spoke **1, 3, 5 or 7** steps ahead of the first on a chosen rim, at distance less than $n$.

This is the cycle-permutation case of Berge–Fulkerson. It does not prescribe the all-spoke matching or settle the conjecture for all bridgeless cubic graphs.

## Check the Lean proof

With Lean and Mathlib pinned to 4.36.0, run from the repository root:

```sh
lake exe cache get
lake build BF
printf 'import BF\n#print axioms BF.bergeFulkerson\n#print axioms BF.oddCover\n' | lake env lean --stdin
```

`BF.bergeFulkerson` quantifies over every admissible length and every permutation of the second rim. `BF.oddCover` proves the stronger conclusion for the same six sets of edges. `BF.completePair` turns a successful trace into the matchings; `BF.shortTrial` proves a successful trace exists.

The [closed window calculation](BF/Calculation.lean) uses `native_decide`, so this step trusts Lean's compiler as well as the kernel. Lean computes its own windows, keeping both orientations and testing the final progress inequalities directly. It does not read a table, call Python or assume a bound on the graph size. Section 8 of the paper explains the correspondence.

## Reproduce the paper

```sh
python3 -B checker/check_windows.py
typst compile paper.typ proof.pdf
```

The standalone Python checker uses only the standard library. It normalizes the orientation, tests 2,372 candidates, and checks that all 121 surviving length-eleven states restrict to `(0123;3332)`. The [paper source](paper.typ) uses Typst's bundled fonts and draws its figure directly.

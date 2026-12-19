/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
Extracted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/c21cc968d1954a9062fcfd7b5ffdb8869b164392/FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean).
Only the cover predicate is retained, verbatim in its original namespace.
The import is reduced to Mathlib for this Lean version; no conjectures are imported.
-/

open SimpleGraph Finset

namespace BergeFulkersonConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- A family of `k` perfect matchings of `G` **covers every edge exactly `m` times** if each
member is a perfect matching and every edge of `G` lies in exactly `m` of them. -/
def IsPerfectMatchingCover (G : SimpleGraph V) (k m : ℕ) (M : Fin k → G.Subgraph) : Prop :=
  (∀ i, (M i).IsPerfectMatching) ∧
    ∀ e ∈ G.edgeSet, (univ.filter fun i => e ∈ (M i).edgeSet).card = m

end BergeFulkersonConjecture

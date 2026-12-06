/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXFront

/-!
# What extraction can return

`extract` searches `frontCircuits n bound`, the circuits over a fixed alphabet
with at most `bound` gates, and returns the first whose graph the equivalence
search identifies with the input's. Its soundness does not depend on the bound,
but its reach does, and the reach is what decides whether the ZX route can win
a circuit: a returned circuit has at most `bound` gates, and the enumeration is
`|alphabet| ^ bound`, so a bound large enough to reach a benchmark circuit is
not a bound the search terminates at.

## Main results

* `gateCount_le_of_mem_frontCircuits` — the enumeration holds what its name says.
* `gateCount_le_of_extract` — so does what extraction returns.
* `zxCompile_eq_self_or_gateCount_le` — the pass either leaves the circuit alone
  or returns one of at most `bound` gates.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph.Builder

open CatCrypt.Quantum.QCircuit

variable {n : ℕ}

/-- Every circuit the enumeration holds has at most `k` gates. -/
theorem gateCount_le_of_mem_frontCircuits {k : ℕ} {c : Circuit n}
    (h : c ∈ frontCircuits n k) : c.gateCount ≤ k := by
  induction k generalizing c with
  | zero =>
    rw [frontCircuits, List.mem_singleton] at h
    rw [h]
    rfl
  | succ k ih =>
    rw [frontCircuits] at h
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact Nat.zero_le _
    · obtain ⟨g, -, hg⟩ := List.mem_flatMap.mp h
      obtain ⟨c', hc', hgc⟩ := List.mem_map.mp hg
      rw [← hgc]
      show 1 + c'.gateCount ≤ k + 1
      have := ih hc'
      omega

/-- **What extraction returns has at most `bound` gates.** -/
theorem gateCount_le_of_extract {fuel bound : ℕ} {g : ResGraph n n} {c : Circuit n}
    (h : extract fuel bound g = some c) : c.gateCount ≤ bound :=
  gateCount_le_of_mem_frontCircuits (List.mem_of_find?_eq_some h)

/-- **The extraction route either leaves the circuit alone or returns one of at
    most `bound` gates.** The enumeration is exponential in `bound`, so on a
    circuit longer than the bound the search terminates at, the first disjunct
    is the one that holds. -/
theorem zxCompile_eq_self_or_gateCount_le (fuel bound : ℕ) (c : Circuit n) :
    zxCompile fuel bound c = c ∨ (zxCompile fuel bound c).gateCount ≤ bound := by
  rw [zxCompile]
  split
  · next s hs =>
    cases he : extract fuel bound (reduceFusedBatch fuel s) with
    | none => exact Or.inl rfl
    | some c' => exact Or.inr (gateCount_le_of_extract he)
  · exact Or.inl rfl

end CatCrypt.Quantum.ZXGraph.Builder

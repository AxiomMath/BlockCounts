/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Defs.BlockBound
public import BlockCountsUnitEquation.Defs.UnitSum
public import Mathlib.NumberTheory.Height.NumberField

/-!
# The conclusion of the reduction (Proposition 3.2)

`HasMinimalRelation F G a a' b b' d` says: there are a number field `k`, a finite set `S` of its
finite places and a constant `C` such that every solution `(f, g)` gives a minimal relation
`∑_{i=0}^{m} cᵢ zᵢ = 0` with `z₀ = 1`, `zᵢ = ∏_ν y_ν ^ {a_{iν}}`, `a_{iν} ∈ {0, 1}`, the `y_ν`
`S`-units of `k`, the `cᵢ ∈ kˣ` (nonzero because the terms are), and
`m + 1 ≤ 2 + d q_d ^ B`, `t ≤ d B + 1`, `h(cᵢ) ≤ C (1 + B)`, `n ≤ C (1 + h([z₀ : ⋯ : z_m]))`,
where `n = n(f, g)`, `B = B(f, g)` and `q_d = binom(d, ⌊d/2⌋)`. These are (3.1)–(3.3) of
Report 3, with the implied constants made one `C`. Heights are Mathlib's `Height.logHeight₁` and
`Height.logHeight` (relative to `k`; the factor `[k : ℚ]` is absorbed into `C`).
-/

@[expose] public section

namespace BlockCountsUnitEquation

open NumberField Height

variable {D : Type*} [Ring D]

/-- The conclusion (3.1)–(3.3) of Proposition 3.2 for the data `F, G, a, a', b, b'` with
`[D : K] = d ^ 2`. -/
def HasMinimalRelation (F G : Set D) (a a' b b' : D) (d : ℕ) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : NumberField k) (S : Finset (FinitePlace k)) (C : ℝ),
    ∀ p ∈ solutionSet F G a a' b b',
      ∃ (m t : ℕ) (c z : Fin (m + 1) → k) (y : Fin t → k) (e : Fin (m + 1) → Fin t → ℕ),
        IsMinimalVanishingSum (fun i ↦ c i * z i) ∧ z 0 = 1 ∧
        (∀ i, z i = ∏ ν, y ν ^ e i ν) ∧ (∀ i ν, e i ν ≤ 1) ∧ (∀ ν, IsSUnit S (y ν)) ∧
        m + 1 ≤ 2 + d * d.choose (d / 2) ^ solutionBlocks F G p ∧
        t ≤ d * solutionBlocks F G p + 1 ∧
        (∀ i, logHeight₁ (c i) ≤ C * (1 + solutionBlocks F G p)) ∧
        (solutionLength F G p : ℝ) ≤ C * (1 + logHeight z)

end BlockCountsUnitEquation

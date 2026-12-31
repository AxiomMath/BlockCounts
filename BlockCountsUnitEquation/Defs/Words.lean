/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Word length and block count

For a subset `S` of a monoid, the semigroup `⟨S⟩` of nonempty finite products of letters of `S` is
Mathlib's `Subsemigroup.closure S`. A *block expression* of `z` is a list
`[(s₁, e₁), …, (s_r, e_r)]` with `sᵢ ∈ S`, `eᵢ > 0` and `z = s₁ ^ e₁ ⋯ s_r ^ e_r`; adjacent
letters may coincide. The word length `ℓ_S z` is the least `e₁ + ⋯ + e_r` and the block count
`B_S z` the least `r`, both over all block expressions of `z` (Report 3, §1).

The problem sheet allows exponents `eᵢ ≥ 0`; deleting zero powers does not change either minimum,
so we follow the report and require `eᵢ > 0`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

variable {M : Type*} [Monoid M]

/-- `w` is a block expression of `z` over `S`: every letter of `w` lies in `S`, every exponent
is positive, and `z` is the product of the powers `s ^ e` in order. -/
def IsBlockExpression (S : Set M) (z : M) (w : List (M × ℕ)) : Prop :=
  (∀ p ∈ w, p.1 ∈ S ∧ 0 < p.2) ∧ (w.map fun p ↦ p.1 ^ p.2).prod = z

/-- The word length `ℓ_S z`: the least total exponent of a block expression of `z` over `S`
(`0` when `z` has none). -/
noncomputable def wordLength (S : Set M) (z : M) : ℕ :=
  sInf {l | ∃ w, IsBlockExpression S z w ∧ (w.map Prod.snd).sum = l}

/-- The block count `B_S z`: the least number of blocks of a block expression of `z` over `S`
(`0` when `z` has none). -/
noncomputable def blockCount (S : Set M) (z : M) : ℕ :=
  sInf {r | ∃ w, IsBlockExpression S z w ∧ w.length = r}

end BlockCountsUnitEquation

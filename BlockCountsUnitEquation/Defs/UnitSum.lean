/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# S-units and minimal vanishing sums

For a number field `k` and a finite set `S` of finite places, an `S`-unit is a nonzero element
with absolute value one at every finite place outside `S` (Report 3, §2.1; the infinite places are
always in `S`). A sum of nonzero terms is *minimal* if it vanishes and no proper nonempty subsum
vanishes (§2.2).
-/

@[expose] public section

namespace BlockCountsUnitEquation

open NumberField

/-- `x` is an `S`-unit: `x ≠ 0` and `|x|_v = 1` for every finite place `v ∉ S`. -/
def IsSUnit {k : Type*} [Field k] [NumberField k] (S : Finset (FinitePlace k)) (x : k) : Prop :=
  x ≠ 0 ∧ ∀ v : FinitePlace k, v ∉ S → v x = 1

/-- The family of terms `a` is a minimal vanishing sum: every term is nonzero, the sum vanishes, and
no proper nonempty subfamily has vanishing sum. -/
def IsMinimalVanishingSum {k ι : Type*} [AddCommMonoid k] [Fintype ι] (a : ι → k) : Prop :=
  (∀ i, a i ≠ 0) ∧ ∑ i, a i = 0 ∧
    ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0

end BlockCountsUnitEquation

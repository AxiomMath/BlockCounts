/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Group.Subsemigroup.Basic

/-!
# Expanding sets

A subset `S` of a `K`-algebra `D` is *expanding* if `det_K (L_z) ≠ 1` for every `z ∈ ⟨S⟩`, where
`L_z : D → D, u ↦ z u` is left multiplication, a `K`-linear map (Report 3, §1).
-/

@[expose] public section

namespace BlockCountsUnitEquation

variable (K : Type*) {D : Type*} [Field K] [Ring D] [Algebra K D]

/-- `S` is expanding over `K`: the `K`-determinant of left multiplication by any element of the
semigroup `⟨S⟩` is not `1`. -/
def IsExpanding (S : Set D) : Prop :=
  ∀ z ∈ Subsemigroup.closure S, LinearMap.det (LinearMap.mulLeft K z) ≠ 1

end BlockCountsUnitEquation

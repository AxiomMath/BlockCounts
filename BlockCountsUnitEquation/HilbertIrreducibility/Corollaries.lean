/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.HilbertIrreducibility.Proof
public import BlockCountsUnitEquation.Main.General
public import BlockCountsUnitEquation.Quaternion.Expanding

/-!
# The general-centre headlines without the Hilbert-irreducibility hypothesis

`hilbertIrreducibility` discharges the hypothesis `hHIT : HilbertIrreducibility` of the
general-centre theorems; these restate them conditional only on the explicit Subspace Theorem.
-/

@[expose] public section

namespace BlockCountsUnitEquation.HIT

open Module Filter Asymptotics

/-- Lemma 3.1 (height-comparing specializations) over any field, unconditionally. -/
theorem hasHeightSpecializations_unconditionalHIT (K : Type) [Field K] :
    HasHeightSpecializations K :=
  BlockCountsUnitEquation.hasHeightSpecializations hilbertIrreducibility K

/-- **Theorem 1.2, `d = 1`**, without the Hilbert-irreducibility hypothesis. -/
theorem finite_solutionSet_of_finrank_eq_one_unconditionalHIT (K D : Type) [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hSub : schmidt_subspace_effective) {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') (h1 : finrank K D = 1) :
    (solutionSet (F : Set D) G a a' b b').Finite :=
  BlockCountsUnitEquation.finite_solutionSet_of_finrank_eq_one K D hSub hilbertIrreducibility hdat h1

/-- **Theorem 1.1** (the weak block bound at scale `L₃`), without the Hilbert-irreducibility
hypothesis. -/
theorem weakBlockBound_scaleL_three_unconditionalHIT (hSub : schmidt_subspace_effective) :
    WeakBlockBound fun n ↦ scaleL 3 n :=
  BlockCountsUnitEquation.weakBlockBound_scaleL_three hSub hilbertIrreducibility

/-- **Corollary 4.1** for every `ψ = o(L₃)`, without the Hilbert-irreducibility hypothesis. -/
theorem strongBlockBound_of_isLittleO_unconditionalHIT (hSub : schmidt_subspace_effective)
    {ψ : ℕ → ℝ} (hψ : ψ =o[atTop] fun n ↦ scaleL 3 n) : StrongBlockBound ψ :=
  BlockCountsUnitEquation.strongBlockBound_of_isLittleO hSub hilbertIrreducibility hψ

/-- **Corollary 4.1, Report 2's scale** `ψ = √(L₄/L₅)`, without the Hilbert-irreducibility
hypothesis. -/
theorem strongBlockBound_sqrt_div_unconditionalHIT (hSub : schmidt_subspace_effective) :
    StrongBlockBound fun n ↦ √(scaleL 4 n / scaleL 5 n) :=
  BlockCountsUnitEquation.strongBlockBound_sqrt_div hSub hilbertIrreducibility

/-- **Corollary 4.1, Report 1's scale** `ψ = 1`, without the Hilbert-irreducibility hypothesis. -/
theorem strongBlockBound_one_unconditionalHIT (hSub : schmidt_subspace_effective) :
    StrongBlockBound fun _ ↦ 1 :=
  BlockCountsUnitEquation.strongBlockBound_one hSub hilbertIrreducibility

/-- **Quaternions, `c = 1`**, without the Hilbert-irreducibility hypothesis. -/
theorem blockBoundHolds_quaternion_one_unconditionalHIT (hSub : schmidt_subspace_effective)
    {F G : Finset (Quaternion ℝ)} (hF : F.Nonempty) (hG : G.Nonempty) (hF₁ : ∀ s ∈ F, 1 < ‖s‖)
    (hG₁ : ∀ s ∈ G, 1 < ‖s‖) {a a' b b' : Quaternion ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0)
    (hb' : b' ≠ 0) :
    BlockBoundHolds (F : Set (Quaternion ℝ)) G a a' b b' (fun n ↦ scaleL 3 n) 1 :=
  BlockCountsUnitEquation.blockBoundHolds_quaternion_one hSub hilbertIrreducibility hF hG hF₁ hG₁
    ha ha' hb hb'

end BlockCountsUnitEquation.HIT

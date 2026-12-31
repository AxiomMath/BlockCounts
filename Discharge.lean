/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
import BlockCountsUnitEquation
import Theorems.Subspace

/-!
# Discharging the explicit Subspace Theorem (and Hilbert irreducibility)

The library states every headline theorem with the explicit hypothesis
`(hSub : schmidt_subspace_effective)`, a verbatim copy of the `Prop` of the same name in
lsernau/abc-lean (package `Arithmetic`, commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`). This
file is not a module: it imports the library together with `Theorems.Subspace` of `Arithmetic`,
proves the copied `Prop` from `Theorems.schmidt_subspace_effective`, and restates the headline
theorems without `hSub` (and, for a general centre, without `hHIT`).

* Number-field centre: every headline holds unconditionally.
* General centre of characteristic zero: the hypothesis `hHIT : HilbertIrreducibility` is
  discharged by `BlockCountsUnitEquation.HIT.hilbertIrreducibility` (the proof of Hilbert's
  irreducibility theorem in `HilbertIrreducibility/`), so every headline, Lemma 3.1
  (`exists_isHeightComparable`) included, holds unconditionally.

The `#print axioms` commands at the end list the axioms each restated theorem rests on.
-/

open Module Filter Asymptotics

namespace BlockCountsUnitEquation

/-- The explicit Subspace Theorem, the library's copy `schmidt_subspace_effective`, holds: it is
`Theorems.schmidt_subspace_effective` of lsernau/abc-lean, whose statement is the copied `Prop`
verbatim. -/
theorem schmidt_subspace_effective_holds : schmidt_subspace_effective :=
  @Theorems.schmidt_subspace_effective

namespace Unconditional

/-! ### A number-field centre -/

section Datum

variable (K D : Type) [Field K] [NumberField K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

/-- **Theorem 1.2, `d = 1`** (number-field centre), unconditionally: the unit equation has only
finitely many solutions. -/
theorem finite_solutionSet_of_finrank_eq_one_of_numberField {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') (h1 : finrank K D = 1) :
    (solutionSet (F : Set D) G a a' b b').Finite :=
  BlockCountsUnitEquation.finite_solutionSet_of_finrank_eq_one_of_numberField
    schmidt_subspace_effective_holds K D hdat h1

/-- **Theorem 1.2, lower bound** (number-field centre), unconditionally: if `[D : K] = d ^ 2` with
`d ≥ 2`, every solution with `n` large satisfies `B ≥ (L₃ n − L₄ n) / log q_d − C`. -/
theorem exists_lowerBound_solutionBlocks_of_numberField {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') {d : ℕ} (hd : finrank K D = d ^ 2) (h2 : 2 ≤ d) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ p ∈ solutionSet (F : Set D) G a a' b b',
      N₀ ≤ solutionLength (F : Set D) G p →
        (scaleL 3 (solutionLength (F : Set D) G p) - scaleL 4 (solutionLength (F : Set D) G p)) /
            Real.log (d.choose (d / 2)) - C ≤ solutionBlocks (F : Set D) G p :=
  BlockCountsUnitEquation.exists_lowerBound_solutionBlocks_of_numberField K D
    schmidt_subspace_effective_holds hdat hd h2

/-- **Theorem 1.2, finiteness** (number-field centre), unconditionally: if `[D : K] = d ^ 2` with
`d ≥ 2` and `0 < c < 1 / log q_d`, only finitely many solutions satisfy `B ≤ c L₃ n`. -/
theorem blockBoundHolds_scaleL_three_of_numberField {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') {d : ℕ} (hd : finrank K D = d ^ 2) (h2 : 2 ≤ d) {c : ℝ}
    (hc₀ : 0 < c) (hc : c < 1 / Real.log (d.choose (d / 2))) :
    BlockBoundHolds (F : Set D) G a a' b b' (fun n ↦ scaleL 3 n) c :=
  BlockCountsUnitEquation.blockBoundHolds_scaleL_three_of_numberField K D
    schmidt_subspace_effective_holds hdat hd h2 hc₀ hc

end Datum

/-- **Theorem 1.1** (number-field centre), unconditionally: the weak block bound holds for
`φ = L₃`. -/
theorem weakBlockBoundNumberField_scaleL_three :
    WeakBlockBoundNumberField fun n ↦ scaleL 3 n :=
  BlockCountsUnitEquation.weakBlockBoundNumberField_scaleL_three schmidt_subspace_effective_holds

/-- **Corollary 4.1** (number-field centre), unconditionally: the strong block bound holds for
every `ψ = o(L₃)`. -/
theorem strongBlockBoundNumberField_of_isLittleO {ψ : ℕ → ℝ}
    (hψ : ψ =o[atTop] fun n ↦ scaleL 3 n) : StrongBlockBoundNumberField ψ :=
  BlockCountsUnitEquation.strongBlockBoundNumberField_of_isLittleO
    schmidt_subspace_effective_holds hψ

/-- **Corollary 4.1, Report 2's scale** (number-field centre), unconditionally: the strong block
bound holds for `ψ = √(L₄/L₅)`. -/
theorem strongBlockBoundNumberField_sqrt_div :
    StrongBlockBoundNumberField fun n ↦ √(scaleL 4 n / scaleL 5 n) :=
  BlockCountsUnitEquation.strongBlockBoundNumberField_sqrt_div schmidt_subspace_effective_holds

/-- **Corollary 4.1, Report 1's scale** (number-field centre), unconditionally: the strong block
bound holds for `ψ = 1`. -/
theorem strongBlockBoundNumberField_one : StrongBlockBoundNumberField fun _ ↦ 1 :=
  BlockCountsUnitEquation.strongBlockBoundNumberField_one schmidt_subspace_effective_holds

/-! ### A general centre of characteristic zero

`BlockCountsUnitEquation.HIT.hilbertIrreducibility` proves `HilbertIrreducibility`, so these take
neither `hSub` nor `hHIT`. -/

/-- **Lemma 3.1** (specializing a multiplicative group), unconditionally. -/
theorem exists_isHeightComparable (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] (Λ : Subgroup Rˣ) (hΛ : Λ.FG) :
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (τ : R →+* k), IsHeightComparable τ Λ :=
  BlockCountsUnitEquation.exists_isHeightComparable HIT.hilbertIrreducibility R Λ hΛ

section Datum

variable (K D : Type) [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

/-- **Theorem 1.2, `d = 1`**, unconditionally: the unit equation has only finitely many
solutions. -/
theorem finite_solutionSet_of_finrank_eq_one {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') (h1 : finrank K D = 1) :
    (solutionSet (F : Set D) G a a' b b').Finite :=
  BlockCountsUnitEquation.finite_solutionSet_of_finrank_eq_one K D
    schmidt_subspace_effective_holds HIT.hilbertIrreducibility hdat h1

/-- **Theorem 1.2, lower bound**, unconditionally: if `[D : K] = d ^ 2` with `d ≥ 2`, every
solution with `n` large satisfies `B ≥ (L₃ n − L₄ n) / log q_d − C`. -/
theorem exists_lowerBound_solutionBlocks {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') {d : ℕ} (hd : finrank K D = d ^ 2) (h2 : 2 ≤ d) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ p ∈ solutionSet (F : Set D) G a a' b b',
      N₀ ≤ solutionLength (F : Set D) G p →
        (scaleL 3 (solutionLength (F : Set D) G p) - scaleL 4 (solutionLength (F : Set D) G p)) /
            Real.log (d.choose (d / 2)) - C ≤ solutionBlocks (F : Set D) G p :=
  BlockCountsUnitEquation.exists_lowerBound_solutionBlocks K D
    schmidt_subspace_effective_holds HIT.hilbertIrreducibility hdat hd h2

/-- **Theorem 1.2, finiteness**, unconditionally: if `[D : K] = d ^ 2` with `d ≥ 2` and
`0 < c < 1 / log q_d`, only finitely many solutions satisfy `B ≤ c L₃ n`. -/
theorem blockBoundHolds_scaleL_three {F G : Finset D} {a a' b b' : D}
    (hdat : IsBlockDatum K F G a a' b b') {d : ℕ} (hd : finrank K D = d ^ 2) (h2 : 2 ≤ d) {c : ℝ}
    (hc₀ : 0 < c) (hc : c < 1 / Real.log (d.choose (d / 2))) :
    BlockBoundHolds (F : Set D) G a a' b b' (fun n ↦ scaleL 3 n) c :=
  BlockCountsUnitEquation.blockBoundHolds_scaleL_three K D
    schmidt_subspace_effective_holds HIT.hilbertIrreducibility hdat hd h2 hc₀ hc

end Datum

/-- **Theorem 1.1**, unconditionally: the weak block bound holds for `φ = L₃`. -/
theorem weakBlockBound_scaleL_three : WeakBlockBound fun n ↦ scaleL 3 n :=
  BlockCountsUnitEquation.weakBlockBound_scaleL_three schmidt_subspace_effective_holds
    HIT.hilbertIrreducibility

/-- **Corollary 4.1**, unconditionally: the strong block bound holds for every `ψ = o(L₃)`. -/
theorem strongBlockBound_of_isLittleO {ψ : ℕ → ℝ} (hψ : ψ =o[atTop] fun n ↦ scaleL 3 n) :
    StrongBlockBound ψ :=
  BlockCountsUnitEquation.strongBlockBound_of_isLittleO schmidt_subspace_effective_holds
    HIT.hilbertIrreducibility hψ

/-- **Corollary 4.1, Report 2's scale**, unconditionally: the strong block bound holds for
`ψ = √(L₄/L₅)`. -/
theorem strongBlockBound_sqrt_div : StrongBlockBound fun n ↦ √(scaleL 4 n / scaleL 5 n) :=
  BlockCountsUnitEquation.strongBlockBound_sqrt_div schmidt_subspace_effective_holds
    HIT.hilbertIrreducibility

/-- **Corollary 4.1, Report 1's scale**, unconditionally: the strong block bound holds for
`ψ = 1`. -/
theorem strongBlockBound_one : StrongBlockBound fun _ ↦ 1 :=
  BlockCountsUnitEquation.strongBlockBound_one schmidt_subspace_effective_holds
    HIT.hilbertIrreducibility

/-- **Quaternions, `c = 1`**, unconditionally: for finite nonempty alphabets `F, G` of quaternions
of norm `> 1` and nonzero `a, a', b, b'`, only finitely many solutions satisfy `B ≤ L₃ n`. -/
theorem blockBoundHolds_quaternion_one {F G : Finset (Quaternion ℝ)} (hF : F.Nonempty)
    (hG : G.Nonempty) (hF₁ : ∀ s ∈ F, 1 < ‖s‖) (hG₁ : ∀ s ∈ G, 1 < ‖s‖) {a a' b b' : Quaternion ℝ}
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    BlockBoundHolds (F : Set (Quaternion ℝ)) G a a' b b' (fun n ↦ scaleL 3 n) 1 :=
  BlockCountsUnitEquation.blockBoundHolds_quaternion_one schmidt_subspace_effective_holds
    HIT.hilbertIrreducibility hF hG hF₁ hG₁ ha ha' hb hb'

end Unconditional

end BlockCountsUnitEquation

/-! ### Axioms -/

#print axioms Theorems.schmidt_subspace_effective
#print axioms BlockCountsUnitEquation.schmidt_subspace_effective_holds
#print axioms BlockCountsUnitEquation.HIT.hilbertIrreducibility

namespace BlockCountsUnitEquation.Unconditional

#print axioms finite_solutionSet_of_finrank_eq_one_of_numberField
#print axioms exists_lowerBound_solutionBlocks_of_numberField
#print axioms blockBoundHolds_scaleL_three_of_numberField
#print axioms weakBlockBoundNumberField_scaleL_three
#print axioms strongBlockBoundNumberField_of_isLittleO
#print axioms strongBlockBoundNumberField_sqrt_div
#print axioms strongBlockBoundNumberField_one
#print axioms exists_isHeightComparable
#print axioms finite_solutionSet_of_finrank_eq_one
#print axioms exists_lowerBound_solutionBlocks
#print axioms blockBoundHolds_scaleL_three
#print axioms weakBlockBound_scaleL_three
#print axioms strongBlockBound_of_isLittleO
#print axioms strongBlockBound_sqrt_div
#print axioms strongBlockBound_one
#print axioms blockBoundHolds_quaternion_one

end BlockCountsUnitEquation.Unconditional

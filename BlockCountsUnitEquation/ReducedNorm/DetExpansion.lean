/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import BlockCountsUnitEquation.Vendor.LinearAlgebra.Matrix.CauchyBinet
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Expanding `det (1 − c f)` through exterior powers

`exteriorMatrix j A` is the matrix of the `j`-th exterior power of `A` in the basis of `j`-subsets:
its `(I, J)` entry is the minor `det A[I, J]`. Then `det (1 − A) = ∑_j (−1)^j tr (⋀^j A)`, `⋀^j` is
multiplicative (Cauchy–Binet) and sends a diagonal matrix to the diagonal of the products over
`j`-subsets. For `f = ∏_ν (P_ν diag(μ_ν) P_ν⁻¹) ^ {e_ν}`, cycling the trace to combine the end
factors gives `det (1 − C f) = ∑_j ∑_I c_I x_I` with
`x_I = ∏_ν (∏_{i ∈ I_ν} μ_{νi})^{e_ν}` and `c_I = (−1)^j ∏_ν (⋀^j T_ν)_{I_ν, I_{ν+1}}`,
`T_ν = P_ν⁻¹ P_{ν+1}` and `T_B = P_B⁻¹ C P_1`
(indices cyclic). The term `j = 0` is the constant `1`.

## Main definitions

* `exteriorMatrix`: The matrix of the `j`-th exterior power of a square matrix.
* `transitionMatrix`: The transition matrices `T_ν`.
* `expansionCoeff`: The coefficient `c_I`.
* `expansionMonomial`: The monomial `x_I`.

## Main results

* `det_one_sub_eq_sum_trace_exteriorMatrix`: `det (1 − A) = ∑_j (−1)^j tr (⋀^j A)`.
* `exteriorMatrix_mul`: `⋀^j (A B) = ⋀^j A ⋀^j B`.
* `exteriorMatrix_diagonal`: `⋀^j` of a diagonal matrix is diagonal.
* `det_one_sub_mul_prod_eq_sum`: `det (1 − C f) = ∑_j ∑_I c_I x_I`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Matrix

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The matrix of `⋀^j A` in the basis of `j`-subsets of `Fin d`: `(I, J) ↦ det A[I, J]`. -/
noncomputable def exteriorMatrix (j : ℕ) (A : Matrix (Fin d) (Fin d) R) :
    Matrix {s : Finset (Fin d) // s.card = j} {s : Finset (Fin d) // s.card = j} R :=
  fun I J ↦ (A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

/-- `det (1 − A)` is the alternating sum of the sums of principal `j × j` minors of `A`. -/
theorem DetExpansion.det_one_sub_eq_sum_minors_orderEmbOfFin (A : Matrix (Fin d) (Fin d) R) :
    (1 - A).det = ∑ j ∈ Finset.range (d + 1), (-1) ^ j *
      ∑ I : {s : Finset (Fin d) // s.card = j},
        (A.submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2)).det := by
  rw [← eval_one_charpolyRev, Polynomial.eval_eq_sum_range' (n := d + 1)
    (Nat.lt_succ_of_le ((natDegree_charpolyRev_le A).trans (by simp)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_charpolyRev, one_pow, mul_one]
  congr 1
  rw [Finset.sum_subtype (p := fun s : Finset (Fin d) ↦ s.card = j) _
    (fun s ↦ by simp [Finset.mem_powersetCard])]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← det_submatrix_equiv_self (I.1.orderIsoOfFin I.2).toEquiv, submatrix_submatrix]
  rfl

/-- `det (1 − A) = ∑_{j=0}^{d} (−1)^j tr (⋀^j A)`. -/
theorem det_one_sub_eq_sum_trace_exteriorMatrix (A : Matrix (Fin d) (Fin d) R) :
    (1 - A).det = ∑ j ∈ Finset.range (d + 1), (-1) ^ j * (exteriorMatrix j A).trace :=
  DetExpansion.det_one_sub_eq_sum_minors_orderEmbOfFin A

/-- **Cauchy–Binet**: `⋀^j (A B) = ⋀^j A ⋀^j B`. -/
theorem exteriorMatrix_mul (j : ℕ) (A B : Matrix (Fin d) (Fin d) R) :
    exteriorMatrix j (A * B) = exteriorMatrix j A * exteriorMatrix j B := by
  ext I J
  simp only [exteriorMatrix, Matrix.mul_apply]
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, det_mul_eq_sum_powersetCard]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun s ↦ Set.powersetCard.mem_iff) _ _
    fun s ↦ rfl

/-- The `(I, J)` minor of `diagonal μ` is `∏_{i ∈ I} μ i` if `I = J` and `0` otherwise. -/
theorem DetExpansion.det_submatrix_diagonal_orderEmbOfFin {j : ℕ} (μ : Fin d → R)
    (I J : {s : Finset (Fin d) // s.card = j}) :
    ((diagonal μ).submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det =
      (diagonal fun K : {s : Finset (Fin d) // s.card = j} ↦ ∏ i ∈ K.1, μ i) I J := by
  by_cases hIJ : I = J
  · subst hIJ
    rw [Matrix.submatrix_diagonal _ _ (I.1.orderEmbOfFin I.2).injective, Matrix.det_diagonal]
    simp only [Matrix.diagonal_apply_eq]
    calc ∏ i, μ (I.1.orderEmbOfFin I.2 i)
          = ∏ i ∈ Finset.image (I.1.orderEmbOfFin I.2) Finset.univ, μ i := by
              rw [Finset.prod_image (I.1.orderEmbOfFin I.2).injective.injOn]
        _ = ∏ i ∈ I.1, μ i := by rw [Finset.image_orderEmbOfFin_univ]
  · rw [Matrix.diagonal_apply_ne _ hIJ]
    obtain ⟨x, hxJ, hxI⟩ := Finset.not_subset.mp fun h ↦
      hIJ (Subtype.ext (Finset.eq_of_subset_of_card_le h (I.2.trans J.2.symm).le).symm)
    have hxJ' : x ∈ Finset.image (J.1.orderEmbOfFin J.2) Finset.univ := by
      rwa [Finset.image_orderEmbOfFin_univ]
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hxJ'
    exact Matrix.det_eq_zero_of_column_eq_zero q fun p ↦ Matrix.diagonal_apply_ne _
      fun hc ↦ hxI (hc ▸ Finset.orderEmbOfFin_mem I.1 I.2 p)

/-- `⋀^j diag(μ) = diag(I ↦ ∏_{i ∈ I} μ i)`. -/
theorem exteriorMatrix_diagonal (j : ℕ) (μ : Fin d → R) :
    exteriorMatrix j (diagonal μ) = diagonal fun I ↦ ∏ i ∈ I.1, μ i :=
  Matrix.ext <| DetExpansion.det_submatrix_diagonal_orderEmbOfFin μ

/-- `⋀^j 1 = 1`. -/
theorem DetExpansion.exteriorMatrix_one (j : ℕ) :
    exteriorMatrix j (1 : Matrix (Fin d) (Fin d) R) = 1 := by
  rw [← diagonal_one, exteriorMatrix_diagonal]
  simp

/-- `exteriorMatrix j` as a monoid homomorphism. -/
noncomputable def DetExpansion.exteriorMatrixHom (j : ℕ) :
    Matrix (Fin d) (Fin d) R →* Matrix {s : Finset (Fin d) // s.card = j}
      {s : Finset (Fin d) // s.card = j} R where
  toFun := exteriorMatrix j
  map_one' := DetExpansion.exteriorMatrix_one j
  map_mul' := exteriorMatrix_mul j

/-- `tr (⋀^j (A B)) = tr (⋀^j (B A))`. -/
theorem DetExpansion.trace_exteriorMatrix_mul_comm (j : ℕ) (A B : Matrix (Fin d) (Fin d) R) :
    (exteriorMatrix j (A * B)).trace = (exteriorMatrix j (B * A)).trace := by
  rw [exteriorMatrix_mul, exteriorMatrix_mul, trace_mul_comm]

/-- The `(a, b)` entry of a product of `m + 1` matrices, as a sum over paths from `a` to `b`. -/
theorem DetExpansion.list_ofFn_prod_apply_eq_sum {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ (m : ℕ) (M : Fin (m + 1) → Matrix n n R) (a b : n),
    (List.ofFn M).prod a b =
      ∑ J : Fin m → n, ∏ ν : Fin (m + 1),
        M ν ((Fin.cons a J : Fin (m + 1) → n) ν) ((Fin.snoc J b : Fin (m + 1) → n) ν) := by
  intro m
  induction m with
  | zero =>
    intro M a b
    simp
    rfl
  | succ m ih =>
    intro M a b
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (m + 1) ↦ n).sum_comp]
    refine Fintype.sum_congr _ _ fun p ↦ ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv, ← Fin.cons_snoc_eq_snoc_cons]

/-- `finRotate` sends `i.castSucc` to `i.succ`. -/
theorem DetExpansion.finRotate_castSucc {m : ℕ} (i : Fin m) :
    finRotate (m + 1) i.castSucc = i.succ :=
  Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]; simp)

/-- The trace of a product of `B ≥ 1` matrices, as a sum over closed paths. -/
theorem DetExpansion.trace_list_prod_ofFn_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {B : ℕ} (hB : 0 < B) (M : Fin B → Matrix n n R) :
    (List.ofFn M).prod.trace = ∑ I : Fin B → n, ∏ ν : Fin B, M ν (I ν) (I (finRotate B ν)) := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, by omega⟩
  simp only [trace, diag, DetExpansion.list_ofFn_prod_apply_eq_sum]
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (m + 1) ↦ n).sum_comp]
  refine Fintype.sum_congr _ _ fun p ↦ Fintype.prod_congr _ _ fun ν ↦ ?_
  congr 1
  induction ν using Fin.lastCases with
  | last => simp [Fin.consEquiv]
  | cast i => simp [Fin.consEquiv]

/-- `Q₀ ∏_i (D_i Q'_i Q_{i+1}) = (∏_i Q_i D_i Q'_i) Q_m`. -/
theorem DetExpansion.list_ofFn_prod_telescope {n : Type*} [Fintype n] [DecidableEq n]
    {m : ℕ} (Q : Fin (m + 1) → Matrix n n R) (D Qi : Fin m → Matrix n n R) :
    Q 0 * (List.ofFn fun i ↦ D i * Qi i * Q i.succ).prod =
      (List.ofFn fun i ↦ Q i.castSucc * D i * Qi i).prod * Q (Fin.last m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have H := ih (fun i => Q i.succ) (fun i => D i.succ) (fun i => Qi i.succ)
    simp only [List.ofFn_succ, List.prod_cons] at *
    simp only [Fin.succ_castSucc, Fin.succ_last] at H
    rw [mul_assoc (D 0 * Qi 0) (Q (Fin.succ 0)), H]
    simp only [Fin.castSucc_zero, mul_assoc]

/-- `(P A P⁻¹) ^ k = P A ^ k P⁻¹` for `P` with invertible determinant. -/
theorem DetExpansion.conj_pow_of_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n R} (hP : IsUnit P.det) (A : Matrix n n R) (k : ℕ) :
    (P * A * P⁻¹) ^ k = P * A ^ k * P⁻¹ := by
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv _ hP]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * A ^ k * P⁻¹ * (P * A * P⁻¹) = P * A ^ k * (P⁻¹ * P) * A * P⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

variable {E : Type*} [Field E]

/-- The transition matrices `T_ν = P_ν⁻¹ P_{ν+1}` (`ν < B`) and `T_B = P_B⁻¹ C P_1` (indices
cyclic, `0`-based here). -/
noncomputable def transitionMatrix {B : ℕ} (C : Matrix (Fin d) (Fin d) E)
    (P : Fin B → Matrix (Fin d) (Fin d) E) (ν : Fin B) : Matrix (Fin d) (Fin d) E :=
  if ν.val + 1 = B then (P ν)⁻¹ * C * P (finRotate B ν) else (P ν)⁻¹ * P (finRotate B ν)

/-- `T_ν = P_ν⁻¹ P_{ν+1}` for `ν < B`. -/
theorem DetExpansion.transitionMatrix_castSucc {n : ℕ} (C : Matrix (Fin d) (Fin d) E)
    (P : Fin (n + 1) → Matrix (Fin d) (Fin d) E) (i : Fin n) :
    transitionMatrix C P i.castSucc = (P i.castSucc)⁻¹ * P i.succ := by
  have hne : (i.castSucc : Fin (n + 1)).val + 1 ≠ n + 1 := by simp; omega
  rw [transitionMatrix, ite_eq_right hne, DetExpansion.finRotate_castSucc]

/-- `T_B = P_B⁻¹ C P_1`. -/
theorem DetExpansion.transitionMatrix_last {n : ℕ} (C : Matrix (Fin d) (Fin d) E)
    (P : Fin (n + 1) → Matrix (Fin d) (Fin d) E) :
    transitionMatrix C P (Fin.last n) = (P (Fin.last n))⁻¹ * C * P 0 := by
  rw [transitionMatrix, ite_eq_left (by simp), finRotate_last]

/-- The coefficient `c_I = (−1)^j ∏_ν (⋀^j T_ν)_{I_ν, I_{ν+1}}`. -/
noncomputable def expansionCoeff {B : ℕ} (j : ℕ) (C : Matrix (Fin d) (Fin d) E)
    (P : Fin B → Matrix (Fin d) (Fin d) E) (I : Fin B → {s : Finset (Fin d) // s.card = j}) : E :=
  (-1) ^ j * ∏ ν : Fin B, exteriorMatrix j (transitionMatrix C P ν) (I ν) (I (finRotate B ν))

/-- The monomial `x_I = ∏_ν (∏_{i ∈ I_ν} μ_{ν i}) ^ {e_ν}`. -/
noncomputable def expansionMonomial {B : ℕ} (j : ℕ) (μ : Fin B → Fin d → E) (e : Fin B → ℕ)
    (I : Fin B → {s : Finset (Fin d) // s.card = j}) : E :=
  ∏ ν : Fin B, (∏ i ∈ (I ν).1, μ ν i) ^ e ν

/-- **The determinant expansion.** For `B ≥ 1` blocks `(P_ν diag(μ_ν) P_ν⁻¹) ^ {e_ν}` with
invertible `P_ν`, `det (1 − C ∏_ν (P_ν diag(μ_ν) P_ν⁻¹) ^ {e_ν}) = ∑_{j=0}^{d} ∑_I c_I x_I`. -/
theorem det_one_sub_mul_prod_eq_sum {B : ℕ} (hB : 0 < B) (C : Matrix (Fin d) (Fin d) E)
    (P : Fin B → Matrix (Fin d) (Fin d) E) (hP : ∀ ν, IsUnit (P ν).det)
    (μ : Fin B → Fin d → E) (e : Fin B → ℕ) :
    (1 - C * (List.ofFn fun ν ↦ (P ν * diagonal (μ ν) * (P ν)⁻¹) ^ e ν).prod).det =
      ∑ j ∈ Finset.range (d + 1), ∑ I : Fin B → {s : Finset (Fin d) // s.card = j},
        expansionCoeff j C P I * expansionMonomial j μ e I := by
  obtain ⟨n, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  set D' : Fin (n + 1) → Matrix (Fin d) (Fin d) E := fun ν ↦ diagonal fun i ↦ μ ν i ^ e ν
    with hD'
  set F := (List.ofFn fun ν ↦ P ν * D' ν * (P ν)⁻¹).prod with hF
  set G := (List.ofFn fun ν ↦ D' ν * transitionMatrix C P ν).prod with hG
  have hpow : ∀ ν, (P ν * diagonal (μ ν) * (P ν)⁻¹) ^ e ν = P ν * D' ν * (P ν)⁻¹ := fun ν ↦ by
    rw [DetExpansion.conj_pow_of_isUnit_det (hP ν), diagonal_pow]
    rfl
  have hkey : P 0 * G = F * C * P 0 := by
    rw [hG, hF, List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat]
    simp only [DetExpansion.transitionMatrix_castSucc, DetExpansion.transitionMatrix_last,
      ← Matrix.mul_assoc]
    rw [DetExpansion.list_ofFn_prod_telescope P (fun i ↦ D' i.castSucc)
      (fun i ↦ (P i.castSucc)⁻¹)]
  have hG' : G = (P 0)⁻¹ * (F * C * P 0) := by
    rw [← hkey, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hP 0), Matrix.one_mul]
  have htr : ∀ j, (exteriorMatrix j (C * F)).trace = (exteriorMatrix j G).trace := by
    intro j
    rw [hG', DetExpansion.trace_exteriorMatrix_mul_comm _ (P 0)⁻¹, Matrix.mul_assoc (F * C),
      Matrix.mul_nonsing_inv _ (hP 0), Matrix.mul_one, DetExpansion.trace_exteriorMatrix_mul_comm]
  have hexp : ∀ j, exteriorMatrix j G = (List.ofFn fun ν ↦
      diagonal (fun I : {s : Finset (Fin d) // s.card = j} ↦ (∏ i ∈ I.1, μ ν i) ^ e ν) *
        exteriorMatrix j (transitionMatrix C P ν)).prod := by
    intro j
    have := map_list_prod (DetExpansion.exteriorMatrixHom (R := E) (d := d) j)
      (List.ofFn fun ν ↦ D' ν * transitionMatrix C P ν)
    rw [List.map_ofFn] at this
    rw [hG]
    refine this.trans (congrArg List.prod (List.ofFn_inj.mpr (funext fun ν ↦ ?_)))
    simp only [Function.comp_apply, map_mul]
    change exteriorMatrix j (D' ν) * _ = _
    rw [hD', exteriorMatrix_diagonal]
    simp only [Finset.prod_pow]
    rfl
  have hFeq : (List.ofFn fun ν ↦ (P ν * diagonal (μ ν) * (P ν)⁻¹) ^ e ν).prod = F := by
    rw [hF]
    exact congrArg List.prod (List.ofFn_inj.mpr (funext hpow))
  rw [hFeq, det_one_sub_eq_sum_trace_exteriorMatrix]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [htr j, hexp j, DetExpansion.trace_list_prod_ofFn_eq_sum (Nat.succ_pos n),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [diagonal_mul, Finset.prod_mul_distrib, expansionCoeff, expansionMonomial]
  ring

end BlockCountsUnitEquation

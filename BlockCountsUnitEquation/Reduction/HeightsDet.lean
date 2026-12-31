/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Heights of determinants of matrix products

The max-form height `Ht x` of a finite tuple `x` over a field with admissible absolute values is
the product over all places `v` of `max (sup_i v (x i)) 1`. For `d × d` matrices, viewed as tuples
of their entries, it is submultiplicative up to a factor `max d 1` at each archimedean place,
subadditive up to a factor `2` at each archimedean place, and it bounds the height of the
determinant. Consequently, for a finite set `A` of matrices and a fixed matrix `C₀`, the
logarithmic height of `det (1 - C₀ * M₁ * ⋯ * M_l)` with all `Mᵢ ∈ A` is `O(1 + l)`.

## Main definitions

* `supAbs`: The supremum of `v (x i)` over the entries of a tuple `x`.
* `Ht`: The max-form multiplicative height of a tuple.
* `P`: The product over all places of a function of the absolute value.
* `flat`: A square matrix viewed as the tuple of its entries.

## Main results

* `Ht_mul_le`: `Ht` of a matrix product is at most `max d 1 ^ r` times the product of the
  heights of the factors, where `r` is the number of archimedean places.
* `Ht_sub_le`: `Ht` of a matrix difference is at most `2 ^ r` times the product of the heights.
* `Ht_det_le`: `Ht ![det M, 1]` is at most `max d! 1 ^ r * Ht (flat M) ^ d`.
* `exists_logHeight₁_det_one_sub_mul_list_prod_le`: The logarithmic height of
  `det (1 - C₀ * l.prod)` is at most `C * (1 + l.length)` for lists `l` of matrices from `A`.
-/

@[expose] public section

namespace BlockCountsUnitEquation.HeightsDet


open Height Height.AdmissibleAbsValues Real

open scoped BigOperators

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-! ## finprod monotonicity -/

/-- If `0 ≤ f ≤ g` pointwise and both have finite multiplicative support, then
`∏ᶠ i, f i ≤ ∏ᶠ i, g i`. -/
theorem my_finprod_le {α : Type*} [DecidableEq α] (f g : α → ℝ)
    (hf : (Function.mulSupport f).Finite) (hg : (Function.mulSupport g).Finite)
    (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    ∏ᶠ i, f i ≤ ∏ᶠ i, g i := by
  have hsub : Function.mulSupport f ⊆ (hf.toFinset ∪ hg.toFinset : Finset α) := by
    rw [Finset.coe_union, hf.coe_toFinset, hg.coe_toFinset]
    exact Set.subset_union_left
  have hsubg : Function.mulSupport g ⊆ (hf.toFinset ∪ hg.toFinset : Finset α) := by
    rw [Finset.coe_union, hf.coe_toFinset, hg.coe_toFinset]
    exact Set.subset_union_right
  rw [finprod_eq_prod_of_mulSupport_subset f hsub, finprod_eq_prod_of_mulSupport_subset g hsubg]
  exact Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i _ => h i)

/-! ## per-place sup of a tuple -/

/-- The supremum `⨆ i, v (x i)` of the absolute values of the entries of a finite tuple `x`. -/
noncomputable def supAbs {ι : Type*} [Fintype ι] (v : AbsoluteValue K ℝ) (x : ι → K) : ℝ :=
  ⨆ i, v (x i)

/-- `supAbs v x` is nonnegative. -/
theorem supAbs_nonneg {ι : Type*} [Fintype ι] (v : AbsoluteValue K ℝ) (x : ι → K) :
    0 ≤ supAbs v x :=
  Real.iSup_nonneg fun _ => v.nonneg _

/-- Each entry satisfies `v (x i) ≤ supAbs v x`. -/
theorem le_supAbs {ι : Type*} [Fintype ι] (v : AbsoluteValue K ℝ) (x : ι → K) (i : ι) :
    v (x i) ≤ supAbs v x :=
  Finite.le_ciSup (f := fun j => v (x j)) i

/-- Each entry satisfies `v (x i) ≤ max (supAbs v x) 1`. -/
theorem le_max_supAbs {ι : Type*} [Fintype ι] (v : AbsoluteValue K ℝ) (x : ι → K) (i : ι) :
    v (x i) ≤ max (supAbs v x) 1 :=
  (le_supAbs v x i).trans (le_max_left _ _)

/-! ## max-form height `Ht` -/

/-- The max-form multiplicative height of a finite tuple `x`: the product over all places `v`,
archimedean ones with multiplicity, of `max (supAbs v x) 1`. -/
noncomputable def Ht {ι : Type*} [Fintype ι] (x : ι → K) : ℝ :=
  (archAbsVal.map (fun v => max (supAbs v x) 1)).prod *
    ∏ᶠ v : nonarchAbsVal, max (supAbs v.val x) 1

/-- The height `Ht x` is at least `1`. -/
theorem one_le_Ht {ι : Type*} [Fintype ι] (x : ι → K) : 1 ≤ Ht x :=
  one_le_mul_of_one_le_of_one_le (Multiset.one_le_prod_map fun _ _ => le_max_right _ _)
    (one_le_finprod fun _ => le_max_right _ _)

/-- The height `Ht x` is positive. -/
theorem Ht_pos {ι : Type*} [Fintype ι] (x : ι → K) : 0 < Ht x :=
  lt_of_lt_of_le one_pos (one_le_Ht x)

/-- If `B ≥ 1` bounds `supAbs v x` at every place `v` and differs from `1` at only finitely many
nonarchimedean places, then `Ht x` is at most the product of `B` over all places. -/
theorem Ht_le {ι : Type*} [Fintype ι] (x : ι → K) (B : AbsoluteValue K ℝ → ℝ)
    (hB1 : ∀ v, 1 ≤ B v) (hx : ∀ v, supAbs v x ≤ B v)
    (hsupp : (Function.mulSupport fun v : nonarchAbsVal => B v.val).Finite) :
    Ht x ≤ (archAbsVal.map B).prod * ∏ᶠ v : nonarchAbsVal, B v.val := by
  classical
  rw [Ht]
  apply mul_le_mul
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => by positivity)
      fun v _ => max_le (hx v) (hB1 v)
  · apply my_finprod_le
    · refine hsupp.subset fun v hv => ?_
      simp only [Function.mem_mulSupport] at hv ⊢
      exact fun hc => hv (max_eq_right ((hx v.val).trans hc.le))
    · exact hsupp
    · intro v
      positivity
    · exact fun v => max_le (hx v.val) (hB1 v.val)
  · exact finprod_nonneg fun v => zero_le_one.trans (le_max_right _ _)
  · exact zero_le_one.trans (Multiset.one_le_prod_map fun v _ => hB1 v)

/-! ## The place-product `P` of a per-place bound `B`. -/

/-- The product of `B v` over all places `v`: the product over the archimedean places, with
multiplicity, times the finite product over the nonarchimedean places. -/
noncomputable def P (B : AbsoluteValue K ℝ → ℝ) : ℝ :=
  (archAbsVal.map B).prod * ∏ᶠ v : nonarchAbsVal, B v.val

/-- `Ht x` is the place-product of `max (supAbs v x) 1`. -/
theorem P_eq_Ht {ι : Type*} [Fintype ι] (x : ι → K) :
    P (fun v => max (supAbs v x) 1) = Ht x := rfl

/-- The place-product is multiplicative for functions with finite nonarchimedean multiplicative
support. -/
theorem P_mul {B C : AbsoluteValue K ℝ → ℝ}
    (hB : (Function.mulSupport fun v : nonarchAbsVal => B v.val).Finite)
    (hC : (Function.mulSupport fun v : nonarchAbsVal => C v.val).Finite) :
    P (fun v => B v * C v) = P B * P C := by
  classical
  rw [P, P, P, Multiset.prod_map_mul, finprod_mul_distrib hB hC]
  ring

/-- The place-product of `f ^ n` is the `n`-th power of the place-product of `f`, for `f` with
finite nonarchimedean multiplicative support. -/
theorem P_pow (f : AbsoluteValue K ℝ → ℝ) (n : ℕ)
    (hf : (Function.mulSupport fun v : nonarchAbsVal => f v.val).Finite) :
    P (fun v => (f v) ^ n) = (P f) ^ n := by
  classical
  rw [P, P, mul_pow, ← Multiset.prod_map_pow, ← finprod_pow hf]

/-- For the pair `![z, 1]`, `supAbs v ![z, 1] = max (v z) 1`. -/
theorem supAbs_pair (v : AbsoluteValue K ℝ) (z : K) : supAbs v ![z, 1] = max (v z) 1 := by
  apply le_antisymm
  · refine Real.iSup_le (fun i => ?_) (zero_le_one.trans (le_max_right _ _))
    fin_cases i
    · simp
    · simp
  · apply max_le
    · simpa using le_supAbs v ![z, 1] 0
    · simpa using le_supAbs v ![z, 1] 1

/-- The height of the pair `![z, 1]` is the multiplicative height `mulHeight₁ z`. -/
theorem Ht_pair (z : K) : Ht ![z, 1] = mulHeight₁ z := by
  rw [Ht, mulHeight₁_eq]
  congr 1
  · rw [Multiset.map_congr rfl (fun v _ => by rw [supAbs_pair, max_assoc, max_self])]
  · apply finprod_congr
    intro v
    rw [supAbs_pair, max_assoc, max_self]

/-- The logarithmic height `logHeight₁ z` is at most `log (Ht ![z, 1])`. -/
theorem logHeight₁_le_log_Ht (z : K) : logHeight₁ z ≤ log (Ht ![z, 1]) := by
  rw [logHeight₁_eq_log_mulHeight₁, Ht_pair]

/-- The place-product of `max (v z) 1` is the multiplicative height `mulHeight₁ z`. -/
theorem P_max_single (z : K) : P (fun v => max (v z) 1) = mulHeight₁ z := by
  rw [← Ht_pair, ← P_eq_Ht]
  congr 1
  ext v
  rw [supAbs_pair, max_assoc, max_self]

/-! ## finiteness of supports -/

/-- For `x : K`, `max (v x) 1 ≠ 1` at only finitely many nonarchimedean places `v`. -/
theorem max_single_finite (x : K) :
    (Function.mulSupport fun v : nonarchAbsVal => max (v.val x) 1).Finite := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.mulSupport]
  · apply Set.Finite.subset ((Height.AdmissibleAbsValues.hasFiniteMulSupport hx : Set.Finite _))
    intro v hv
    simp only [Function.mem_mulSupport] at hv ⊢
    intro hc
    apply hv
    rw [hc, max_eq_right (by norm_num)]

/-- For a finite tuple `x`, `max (supAbs v x) 1 ≠ 1` at only finitely many nonarchimedean
places `v`. -/
theorem max_supAbs_finite {ι : Type*} [Fintype ι] (x : ι → K) :
    (Function.mulSupport fun v : nonarchAbsVal => max (supAbs v.val x) 1).Finite := by
  classical
  set S : Finset nonarchAbsVal :=
    (Finset.univ : Finset ι).biUnion (fun i => (max_single_finite (x i)).toFinset) with hS
  apply Set.Finite.subset S.finite_toSet
  intro v hv
  simp only [Function.mem_mulSupport] at hv
  rw [hS, Finset.coe_biUnion, Set.mem_iUnion₂]
  by_contra hcon
  push Not at hcon
  apply hv
  have hle : supAbs v.val x ≤ 1 := by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    have hi : max (v.val (x i)) 1 = 1 := by
      by_contra hne
      have hmem : v ∈ (max_single_finite (x i)).toFinset :=
        (Set.Finite.mem_toFinset _).mpr (Function.mem_mulSupport.mpr hne)
      exact hcon i (Finset.mem_univ i) (Finset.mem_coe.mpr hmem)
    exact (le_max_left _ _).trans hi.le
  rw [max_eq_right hle]

/-- If `supAbs v x ≤ c * g v` at the archimedean places and `supAbs v x ≤ g v` at the
nonarchimedean places, with `1 ≤ c` and `1 ≤ g`, then `Ht x ≤ c ^ r * P g`, where `r` is the
number of archimedean places counted with multiplicity. -/
theorem Ht_le_pow_mul_P {ι : Type*} [Fintype ι] (x : ι → K) {c : ℝ} (hc : 1 ≤ c)
    (g : AbsoluteValue K ℝ → ℝ) (hg1 : ∀ v, 1 ≤ g v)
    (hgsupp : (Function.mulSupport fun v : nonarchAbsVal => g v.val).Finite)
    (harch : ∀ v, supAbs v x ≤ c * g v)
    (hnon : ∀ v : nonarchAbsVal, supAbs v.val x ≤ g v.val) :
    Ht x ≤ c ^ (archAbsVal (K := K)).card * P g := by
  classical
  have hA : (archAbsVal.map fun v => max (supAbs v x) 1).prod ≤
      c ^ (archAbsVal (K := K)).card * (archAbsVal.map g).prod := by
    calc (archAbsVal.map fun v => max (supAbs v x) 1).prod
        ≤ (archAbsVal.map fun v => c * g v).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => by positivity)
            fun v _ => max_le (harch v) (one_le_mul_of_one_le_of_one_le hc (hg1 v))
      _ = c ^ (archAbsVal (K := K)).card * (archAbsVal.map g).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  rw [Ht, P, ← mul_assoc]
  exact mul_le_mul hA (my_finprod_le _ _ (max_supAbs_finite x) hgsupp
      (fun v => zero_le_one.trans (le_max_right _ _)) fun v => max_le (hnon v) (hg1 v.val))
    (finprod_nonneg fun v => zero_le_one.trans (le_max_right _ _))
    (mul_nonneg (pow_nonneg (zero_le_one.trans hc) _)
      (zero_le_one.trans (Multiset.one_le_prod_map fun v _ => hg1 v)))

/-! ## flatten a matrix -/

/-- A square matrix `M` as the tuple of its entries, indexed by pairs `(i, j)`. -/
noncomputable def flat {d : ℕ} (M : Matrix (Fin d) (Fin d) K) : (Fin d × Fin d) → K :=
  fun ij => M ij.1 ij.2

/-- At any place `v`, the largest entry of `M * N` satisfies
`supAbs v (flat (M * N)) ≤ d * max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1`. -/
theorem supAbs_flat_mul_le_arch {d : ℕ} (v : AbsoluteValue K ℝ)
    (M N : Matrix (Fin d) (Fin d) K) :
    supAbs v (flat (M * N)) ≤
      (d : ℝ) * max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1 := by
  refine Real.iSup_le (fun ⟨t, j⟩ => ?_) (by positivity)
  change v ((M * N) t j) ≤ _
  rw [Matrix.mul_apply]
  calc v (∑ s, M t s * N s j) ≤ ∑ s : Fin d, v (M t s * N s j) := v.sum_le _ _
    _ ≤ ∑ _s : Fin d, max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1 := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [map_mul]
        exact mul_le_mul (le_max_supAbs v (flat M) (t, s)) (le_max_supAbs v (flat N) (s, j))
          (v.nonneg _) (zero_le_one.trans (le_max_right _ _))
    _ = (d : ℝ) * max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- At a nonarchimedean place `v`, the largest entry of `M * N` satisfies
`supAbs v (flat (M * N)) ≤ max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1`. -/
theorem supAbs_flat_mul_le_nonarch {d : ℕ} (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (M N : Matrix (Fin d) (Fin d) K) :
    supAbs v (flat (M * N)) ≤ max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1 := by
  refine Real.iSup_le (fun ⟨t, j⟩ => ?_) (by positivity)
  change v ((M * N) t j) ≤ _
  rw [Matrix.mul_apply]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨t, Finset.mem_univ _⟩
  refine (hv.apply_sum_le_sup hne).trans (Finset.sup'_le hne _ fun s _ => ?_)
  rw [map_mul]
  exact mul_le_mul (le_max_supAbs v (flat M) (t, s)) (le_max_supAbs v (flat N) (s, j))
    (v.nonneg _) (zero_le_one.trans (le_max_right _ _))

/-- For finite tuples `x` and `y`, `max (supAbs v x) 1 * max (supAbs v y) 1 ≠ 1` at only finitely
many nonarchimedean places `v`. -/
theorem max_supAbs_mul_finite {ι : Type*} [Fintype ι] (x y : ι → K) :
    (Function.mulSupport fun v : nonarchAbsVal =>
        max (supAbs v.val x) 1 * max (supAbs v.val y) 1).Finite := by
  classical
  apply Set.Finite.subset ((max_supAbs_finite x).union (max_supAbs_finite y))
  intro v hv
  simp only [Function.mem_mulSupport] at hv ⊢
  simp only [Set.mem_union]
  by_contra hcon
  apply hv
  rw [not_or] at hcon
  have h1 : max (supAbs v.val x) 1 = 1 := not_not.mp hcon.1
  have h2 : max (supAbs v.val y) 1 = 1 := not_not.mp hcon.2
  rw [h1, h2, mul_one]

/-- At any place `v`, the largest entry of `M - N` satisfies
`supAbs v (flat (M - N)) ≤ max (supAbs v (flat M)) 1 + max (supAbs v (flat N)) 1`. -/
theorem supAbs_flat_sub_le_arch {d : ℕ} (v : AbsoluteValue K ℝ)
    (M N : Matrix (Fin d) (Fin d) K) :
    supAbs v (flat (M - N)) ≤
      max (supAbs v (flat M)) 1 + max (supAbs v (flat N)) 1 := by
  refine Real.iSup_le (fun ⟨t, j⟩ => ?_) (by positivity)
  change v ((M - N) t j) ≤ max (supAbs v (flat M)) 1 + max (supAbs v (flat N)) 1
  rw [Matrix.sub_apply]
  calc v (M t j - N t j) ≤ v (M t j) + v (N t j) := by
        have h := AbsoluteValue.add_le v (M t j) (-(N t j))
        rwa [AbsoluteValue.map_neg, ← sub_eq_add_neg] at h
    _ ≤ max (supAbs v (flat M)) 1 + max (supAbs v (flat N)) 1 :=
        add_le_add (le_max_supAbs v (flat M) (t, j)) (le_max_supAbs v (flat N) (t, j))

/-- At a nonarchimedean place `v`, the largest entry of `M - N` satisfies
`supAbs v (flat (M - N)) ≤ max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1`. -/
theorem supAbs_flat_sub_le_nonarch {d : ℕ} (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (M N : Matrix (Fin d) (Fin d) K) :
    supAbs v (flat (M - N)) ≤ max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1 := by
  refine Real.iSup_le (fun ⟨t, j⟩ => ?_) (by positivity)
  change v ((M - N) t j) ≤ max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1
  rw [Matrix.sub_apply]
  calc v (M t j - N t j) ≤ max (v (M t j)) (v (N t j)) := by
        have h := hv (M t j) (-(N t j))
        rwa [AbsoluteValue.map_neg, ← sub_eq_add_neg] at h
    _ ≤ max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1 := by
        apply max_le
        · exact (le_max_supAbs v (flat M) (t, j)).trans
            (le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (le_max_right _ _))
        · exact (le_max_supAbs v (flat N) (t, j)).trans
            (le_mul_of_one_le_left (zero_le_one.trans (le_max_right _ _)) (le_max_right _ _))

/-- The height of a difference of square matrices satisfies
`Ht (flat (M - N)) ≤ 2 ^ r * Ht (flat M) * Ht (flat N)`, where `r` is the number of archimedean
places counted with multiplicity. -/
theorem Ht_sub_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) K) :
    Ht (flat (M - N)) ≤
      (2:ℝ) ^ (archAbsVal (K := K)).card * Ht (flat M) * Ht (flat N) := by
  have hab : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * (a * b) := fun a b ha hb => by
    nlinarith
  calc Ht (flat (M - N))
      ≤ (2:ℝ) ^ (archAbsVal (K := K)).card *
          P (fun v => max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1) :=
        Ht_le_pow_mul_P _ one_le_two _
          (fun v => one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _))
          (max_supAbs_mul_finite _ _)
          (fun v => (supAbs_flat_sub_le_arch v M N).trans
            (hab _ _ (le_max_right _ _) (le_max_right _ _)))
          fun v => supAbs_flat_sub_le_nonarch v.val
            (Height.AdmissibleAbsValues.isNonarchimedean v.val v.prop) M N
    _ = (2:ℝ) ^ (archAbsVal (K := K)).card * Ht (flat M) * Ht (flat N) := by
        rw [P_mul (B := fun v => max (supAbs v (flat M)) 1)
          (C := fun v => max (supAbs v (flat N)) 1) (max_supAbs_finite _) (max_supAbs_finite _),
          P_eq_Ht, P_eq_Ht]
        ring

/-- The height of a product of `d × d` matrices satisfies
`Ht (flat (M * N)) ≤ max d 1 ^ r * Ht (flat M) * Ht (flat N)`, where `r` is the number of
archimedean places counted with multiplicity. -/
theorem Ht_mul_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) K) :
    Ht (flat (M * N)) ≤
      (max (d:ℝ) 1) ^ (archAbsVal (K := K)).card * Ht (flat M) * Ht (flat N) := by
  calc Ht (flat (M * N))
      ≤ (max (d:ℝ) 1) ^ (archAbsVal (K := K)).card *
          P (fun v => max (supAbs v (flat M)) 1 * max (supAbs v (flat N)) 1) :=
        Ht_le_pow_mul_P _ (le_max_right _ _) _
          (fun v => one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _))
          (max_supAbs_mul_finite _ _)
          (fun v => ((supAbs_flat_mul_le_arch v M N).trans_eq (mul_assoc _ _ _)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          fun v => supAbs_flat_mul_le_nonarch v.val
            (Height.AdmissibleAbsValues.isNonarchimedean v.val v.prop) M N
    _ = (max (d:ℝ) 1) ^ (archAbsVal (K := K)).card * Ht (flat M) * Ht (flat N) := by
        rw [P_mul (B := fun v => max (supAbs v (flat M)) 1)
          (C := fun v => max (supAbs v (flat N)) 1) (max_supAbs_finite _) (max_supAbs_finite _),
          P_eq_Ht, P_eq_Ht]
        ring

/-! ## determinant per-place bounds -/

/-- At any place `v`, each term of the Leibniz expansion of `det M` satisfies
`v (sign σ • ∏ i, M (σ i) i) ≤ supAbs v (flat M) ^ d`. -/
theorem v_sign_smul_prod_le {d : ℕ} (v : AbsoluteValue K ℝ) (M : Matrix (Fin d) (Fin d) K)
    (σ : Equiv.Perm (Fin d)) :
    v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ supAbs v (flat M) ^ d := by
  have hsign : v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = v (∏ i, M (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign]
  calc v (∏ i, M (σ i) i) = ∏ i, v (M (σ i) i) := v.map_prod _ _
    _ ≤ ∏ _i : Fin d, supAbs v (flat M) :=
        Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => le_supAbs v (flat M) (σ i, i)
    _ = supAbs v (flat M) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- At any place `v`, `v (det M) ≤ d! * supAbs v (flat M) ^ d`. -/
theorem v_det_le_arch {d : ℕ} (v : AbsoluteValue K ℝ) (M : Matrix (Fin d) (Fin d) K) :
    v (M.det) ≤ (Nat.factorial d : ℝ) * (supAbs v (flat M)) ^ d := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin d), v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (supAbs v (flat M)) ^ d :=
        Finset.sum_le_sum fun σ _ => v_sign_smul_prod_le v M σ
    _ = (Nat.factorial d : ℝ) * (supAbs v (flat M)) ^ d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- At a nonarchimedean place `v`, `v (det M) ≤ supAbs v (flat M) ^ d`. -/
theorem v_det_le_nonarch {d : ℕ} (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (M : Matrix (Fin d) (Fin d) K) :
    v (M.det) ≤ (supAbs v (flat M)) ^ d := by
  rw [Matrix.det_apply]
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin d))).Nonempty :=
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  exact (hv.apply_sum_le_sup hne).trans
    (Finset.sup'_le hne _ fun σ _ => v_sign_smul_prod_le v M σ)

/-- The height of the determinant of a `d × d` matrix satisfies
`Ht ![det M, 1] ≤ max d! 1 ^ r * Ht (flat M) ^ d`, where `r` is the number of archimedean places
counted with multiplicity. -/
theorem Ht_det_le {d : ℕ} (M : Matrix (Fin d) (Fin d) K) :
    Ht ![M.det, 1] ≤
      (max (Nat.factorial d : ℝ) 1) ^ (archAbsVal (K:=K)).card * (Ht (flat M)) ^ d := by
  have hg1 : ∀ v : AbsoluteValue K ℝ, 1 ≤ max (supAbs v (flat M)) 1 ^ d :=
    fun v => one_le_pow₀ (le_max_right _ _)
  have hpow : ∀ v : AbsoluteValue K ℝ,
      supAbs v (flat M) ^ d ≤ max (supAbs v (flat M)) 1 ^ d :=
    fun v => pow_le_pow_left₀ (supAbs_nonneg v (flat M)) (le_max_left _ _) d
  have hsupp : (Function.mulSupport fun v : nonarchAbsVal =>
      max (supAbs v.val (flat M)) 1 ^ d).Finite := by
    refine (max_supAbs_finite (flat M)).subset fun v hv => ?_
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun hc => hv (by rw [hc, one_pow])
  calc Ht ![M.det, 1]
      ≤ (max (Nat.factorial d : ℝ) 1) ^ (archAbsVal (K:=K)).card *
          P (fun v => max (supAbs v (flat M)) 1 ^ d) :=
        Ht_le_pow_mul_P _ (le_max_right _ _) _ hg1 hsupp
          (fun v => (supAbs_pair v _).trans_le (max_le ((v_det_le_arch v M).trans
            (mul_le_mul (le_max_left _ _) (hpow v) (pow_nonneg (supAbs_nonneg _ _) _)
              (zero_le_one.trans (le_max_right _ _))))
            (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (hg1 v))))
          fun v => (supAbs_pair v.val _).trans_le (max_le ((v_det_le_nonarch v.val
            (Height.AdmissibleAbsValues.isNonarchimedean v.val v.prop) M).trans (hpow v.val))
            (hg1 v.val))
    _ = (max (Nat.factorial d : ℝ) 1) ^ (archAbsVal (K:=K)).card * (Ht (flat M)) ^ d := by
        rw [P_pow (fun v => max (supAbs v (flat M)) 1) d (max_supAbs_finite _), P_eq_Ht]

/-- For a list `l` of `d × d` matrices from a finite set `A`, the height of their product is at
most `(max d 1 ^ r * ∑ N ∈ A, Ht (flat N)) ^ l.length * Ht (flat 1)`, where `r` is the number of
archimedean places counted with multiplicity. -/
theorem Ht_flat_prod_le {d : ℕ} (A : Finset (Matrix (Fin d) (Fin d) K))
    (l : List (Matrix (Fin d) (Fin d) K)) (hl : ∀ M ∈ l, M ∈ A) :
    Ht (flat l.prod) ≤
      ((max (d:ℝ) 1) ^ (archAbsVal (K:=K)).card * ∑ N ∈ A, Ht (flat N)) ^ l.length
        * Ht (flat (1 : Matrix (Fin d) (Fin d) K)) := by
  classical
  induction l with
  | nil => simp
  | cons N l ih =>
    have hNbound : Ht (flat N) ≤ ∑ M ∈ A, Ht (flat M) :=
      Finset.single_le_sum (fun i _ => (Ht_pos _).le) (hl N (by simp))
    simp only [List.prod_cons, List.length_cons]
    calc Ht (flat (N * l.prod))
        ≤ (max (d:ℝ) 1) ^ (archAbsVal (K:=K)).card * Ht (flat N) * Ht (flat l.prod) :=
          Ht_mul_le N l.prod
      _ ≤ (max (d:ℝ) 1) ^ (archAbsVal (K:=K)).card * (∑ M ∈ A, Ht (flat M))
            * (((max (d:ℝ) 1) ^ (archAbsVal (K:=K)).card * ∑ M ∈ A, Ht (flat M)) ^ l.length
              * Ht (flat (1 : Matrix (Fin d) (Fin d) K))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hNbound (by positivity))
            (ih fun M hM => hl M (by simp [hM])) (Ht_pos _).le
            (zero_le_one.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _))
              ((one_le_Ht _).trans hNbound)))
      _ = ((max (d:ℝ) 1) ^ (archAbsVal (K:=K)).card * ∑ N ∈ A, Ht (flat N)) ^ (l.length + 1)
            * Ht (flat (1 : Matrix (Fin d) (Fin d) K)) := by ring

/-! ## Heights of `det (1 - C₀ * M₁ * ⋯ * M_l)` -/

/-- If `0 < x ≤ a * b ^ n` with `1 ≤ a` and `1 ≤ b`, then
`log x ≤ (log a + log b) * (1 + n)`. -/
theorem log_le_of_le_mul_pow {x a b : ℝ} {n : ℕ} (hx : 0 < x) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : x ≤ a * b ^ n) : Real.log x ≤ (Real.log a + Real.log b) * (1 + n) := by
  calc Real.log x ≤ Real.log (a * b ^ n) := Real.log_le_log hx h
    _ = Real.log a + n * Real.log b := by
        rw [Real.log_mul (zero_lt_one.trans_le ha).ne'
          (pow_pos (zero_lt_one.trans_le hb) n).ne', Real.log_pow]
    _ ≤ (Real.log a + Real.log b) * (1 + n) := by
        nlinarith [Real.log_nonneg ha, Real.log_nonneg hb, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- For a finite set `A` of `d × d` matrices and a matrix `C₀`, there is a constant `C` such that
`logHeight₁ (det (1 - C₀ * l.prod)) ≤ C * (1 + l.length)` for every list `l` of elements of
`A`. -/
theorem exists_logHeight₁_det_one_sub_mul_list_prod_le {d : ℕ}
    (A : Finset (Matrix (Fin d) (Fin d) K)) (C₀ : Matrix (Fin d) (Fin d) K) :
    ∃ C : ℝ, ∀ (l : List (Matrix (Fin d) (Fin d) K)), (∀ M ∈ l, M ∈ A) →
      logHeight₁ (1 - C₀ * l.prod).det ≤ C * (1 + l.length) := by
  classical
  set r : ℕ := (archAbsVal (K := K)).card
  set H1 : ℝ := Ht (flat (1 : Matrix (Fin d) (Fin d) K)) with hH1
  have hH1pos : 0 < H1 := Ht_pos _
  have hH1ge1 : (1:ℝ) ≤ H1 := one_le_Ht _
  have hC0pos : 0 < Ht (flat C₀) := Ht_pos _
  set Caff : ℝ := (2:ℝ) ^ r * H1 * (max (d:ℝ) 1) ^ r * Ht (flat C₀) * H1 with hCaff
  have hCaff1 : (1:ℝ) ≤ Caff := by
    rw [hCaff]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
        hH1ge1) (one_le_pow₀ (le_max_right _ _))) (one_le_Ht _)) hH1ge1
  have hCaffpos : 0 < Caff := lt_of_lt_of_le one_pos hCaff1
  set Cmul : ℝ := (max (d:ℝ) 1) ^ r * ∑ N ∈ A, Ht (flat N) with hCmul
  have hCmul_nn : (0:ℝ) ≤ Cmul := by
    rw [hCmul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun N _ => (Ht_pos _).le)
  set A0 : ℝ := (max (Nat.factorial d : ℝ) 1) ^ r * Caff ^ d with hA0
  have hA01 : (1:ℝ) ≤ A0 := by
    rw [hA0]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _)) (one_le_pow₀ hCaff1)
  set B0 : ℝ := max (Cmul ^ d) 1
  have hB01 : (1:ℝ) ≤ B0 := le_max_right _ _
  have hCmuld_le : Cmul ^ d ≤ B0 := le_max_left _ _
  refine ⟨Real.log A0 + Real.log B0, fun l hl => ?_⟩
  have haffine : Ht (flat (1 - C₀ * l.prod)) ≤ Caff * Cmul ^ l.length := by
    calc Ht (flat ((1 : Matrix (Fin d) (Fin d) K) - C₀ * l.prod))
        ≤ (2:ℝ) ^ r * Ht (flat (1 : Matrix (Fin d) (Fin d) K)) * Ht (flat (C₀ * l.prod)) :=
          Ht_sub_le _ _
      _ ≤ (2:ℝ) ^ r * H1 * ((max (d:ℝ) 1) ^ r * Ht (flat C₀) * Ht (flat l.prod)) := by
          apply mul_le_mul (by rw [hH1]) (Ht_mul_le C₀ l.prod) (Ht_pos _).le (by positivity)
      _ ≤ (2:ℝ) ^ r * H1 * ((max (d:ℝ) 1) ^ r * Ht (flat C₀) * (Cmul ^ l.length * H1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left (Ht_flat_prod_le A l hl) (by positivity)
      _ = Caff * Cmul ^ l.length := by rw [hCaff]; ring
  have hbound : Ht ![(1 - C₀ * l.prod).det, 1] ≤ A0 * B0 ^ l.length := by
    calc Ht ![(1 - C₀ * l.prod).det, 1]
        ≤ (max (Nat.factorial d : ℝ) 1) ^ r * (Ht (flat (1 - C₀ * l.prod))) ^ d := Ht_det_le _
      _ ≤ (max (Nat.factorial d : ℝ) 1) ^ r * (Caff * Cmul ^ l.length) ^ d := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (Ht_pos _).le haffine d
      _ = (max (Nat.factorial d : ℝ) 1) ^ r * Caff ^ d * (Cmul ^ d) ^ l.length := by ring
      _ ≤ (max (Nat.factorial d : ℝ) 1) ^ r * Caff ^ d * B0 ^ l.length := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_left₀ (pow_nonneg hCmul_nn d) hCmuld_le
      _ = A0 * B0 ^ l.length := by rw [hA0]
  exact (logHeight₁_le_log_Ht _).trans
    (log_le_of_le_mul_pow (Ht_pos _) hA01 hB01 hbound)

end BlockCountsUnitEquation.HeightsDet

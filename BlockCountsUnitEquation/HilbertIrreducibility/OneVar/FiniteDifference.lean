/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib

/-!
# The mean value theorem for iterated forward differences

`Δ_r^K φ(x) = Σᵢ (-1)^{K-i} (K choose i) φ(x + i r) = r^K φ^{(K)}(ξ)` for some `ξ ∈ [x, x + K r]`.
-/

@[expose] public section

namespace BlockCountsUnitEquation.HIT

namespace FwdDiff

/-- The `K`-th forward difference of `φ` with step `r`, as a function of the base point. -/
noncomputable def g (φ : ℝ → ℝ) (K : ℕ) (r : ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (K + 1), (-1 : ℝ) ^ (K - i) * (K.choose i : ℝ) * φ (t + i * r)

/-- The derivative of the forward difference `g φ K r` is the forward difference of `deriv φ`. -/
lemma hasDerivAt_g (φ : ℝ → ℝ) (K : ℕ) (r : ℝ) (t : ℝ)
    (hd : ∀ i ∈ Finset.range (K + 1), HasDerivAt φ (deriv φ (t + i * r)) (t + i * r)) :
    HasDerivAt (g φ K r) (g (deriv φ) K r t) t := by
  have key : HasDerivAt (∑ i ∈ Finset.range (K + 1),
      fun t => (-1 : ℝ) ^ (K - i) * (K.choose i : ℝ) * φ (t + i * r))
      (∑ i ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ (K - i) * (K.choose i : ℝ) * deriv φ (t + i * r)) t := by
    apply HasDerivAt.sum
    intro i hi
    exact ((hd i hi).comp_add_const t (i * r)).const_mul ((-1 : ℝ) ^ (K - i) * (K.choose i : ℝ))
  have hfun : (∑ i ∈ Finset.range (K + 1),
      fun t => (-1 : ℝ) ^ (K - i) * (K.choose i : ℝ) * φ (t + i * r))
      = g φ K r := by
    funext t
    simp [g, Finset.sum_apply]
  rwa [hfun] at key

/-- The forward difference recurrence. -/
lemma g_succ (φ : ℝ → ℝ) (K : ℕ) (r : ℝ) (t : ℝ) :
    g φ (K+1) r t = g φ K r (t + r) - g φ K r t := by
  unfold g
  have hshift : ∀ i : ℕ, t + r + (i : ℝ) * r = t + ((i : ℝ) + 1) * r := fun i => by ring
  simp only [hshift]
  rw [Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ (K + 1 - j) * ((K+1).choose j : ℝ) *
    φ (t + (j : ℝ) * r)) (K+1),
    Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ (K - i) * (K.choose i : ℝ) *
    φ (t + (i : ℝ) * r)) K,
    Finset.sum_range_succ (fun i => (-1 : ℝ) ^ (K - i) * (K.choose i : ℝ) *
    φ (t + ((i : ℝ) + 1) * r)) K,
    Finset.sum_range_succ (fun j => (-1 : ℝ) ^ (K + 1 - (j+1)) * ((K+1).choose (j+1) : ℝ) *
    φ (t + ((j+1:ℕ):ℝ) * r)) K]
  push_cast
  have hsum : (∑ x ∈ Finset.range K, (-1 : ℝ) ^ (K - x) * ((K + 1).choose (x + 1) : ℝ) *
        φ (t + ((x:ℝ) + 1) * r))
      = ∑ x ∈ Finset.range K, ((-1 : ℝ) ^ (K - x) * (K.choose x : ℝ) * φ (t + ((x:ℝ) + 1) * r) -
        (-1 : ℝ) ^ (K - (x + 1)) * (K.choose (x + 1) : ℝ) * φ (t + ((x:ℝ) + 1) * r)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hsign : (-1 : ℝ) ^ (K - (k + 1)) = -((-1 : ℝ) ^ (K - k)) := by
      have : K - (k + 1) + 1 = K - k := by omega
      rw [← this]
      ring
    rw [Nat.choose_succ_succ K k, hsign]
    push_cast
    ring
  rw [hsum]
  have hc1 : (-1 : ℝ) ^ (K - K) * ((K + 1).choose (K + 1) : ℝ) = 1 := by simp
  have hc2 : (-1 : ℝ) ^ (K - K) * (K.choose K : ℝ) = 1 := by simp
  have hc3 : (-1 : ℝ) ^ (K + 1) * ((K + 1).choose 0 : ℝ) = (-1 : ℝ) ^ (K + 1) := by simp
  have hc4 : (-1 : ℝ) ^ (K - 0) * (K.choose 0 : ℝ) = (-1 : ℝ) ^ K := by simp
  rw [hc1, hc2, hc3, hc4]
  have hpow : (-1 : ℝ) ^ (K + 1) = -((-1 : ℝ) ^ K) := by rw [pow_succ]; ring
  rw [hpow]
  have harg2 : ∀ x : ℕ, t + ((x:ℝ) + 1) * r = t + r + r * (x:ℝ) := fun x => by ring
  simp only [harg2]
  rw [Finset.sum_sub_distrib]
  ring

/-- Under the hypotheses of `main` at `K + 1`, `φ` is differentiable at every node `t + i r`. -/
lemma hasDerivAt_add_mul_of_iteratedDeriv {φ : ℝ → ℝ} {K : ℕ} {x r t : ℝ} (hr : 0 < r)
    (hφ : ∀ k < K + 1, ∀ t ∈ Set.Icc x (x + ((K + 1 : ℕ) : ℝ) * r),
      HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ t) t)
    (ht : t ∈ Set.Icc x (x + r)) :
    ∀ i ∈ Finset.range (K + 1), HasDerivAt φ (deriv φ (t + i * r)) (t + i * r) := by
  intro i hi
  have hmem : t + i * r ∈ Set.Icc x (x + ((K:ℝ) + 1) * r) := by
    rw [Finset.mem_range] at hi
    constructor
    · have : (0:ℝ) ≤ (i:ℝ) * r := by positivity
      linarith [ht.1]
    · have hiK : (i:ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ hi
      have : (i:ℝ) * r ≤ K * r := by nlinarith [hr]
      nlinarith [hr, ht.2]
  simpa [iteratedDeriv_zero, iteratedDeriv_one] using
    hφ 0 (by omega) (t + i * r) (by push_cast; exact hmem)

/-- The mean value theorem for iterated forward differences, by induction on `K`. -/
lemma main (K : ℕ) : ∀ (φ : ℝ → ℝ) (x r : ℝ), 0 < r →
    (∀ k < K, ∀ t ∈ Set.Icc x (x + K * r),
      HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ t) t) →
    ∃ ξ ∈ Set.Icc x (x + K * r), g φ K r x = r ^ K * iteratedDeriv K φ ξ := by
  induction K with
  | zero =>
    intro φ x r hr hφ
    refine ⟨x, ?_, ?_⟩
    · simp
    · simp [g, iteratedDeriv_zero]
  | succ K ih =>
    intro φ x r hr hφ
    have hcont : ContinuousOn (g φ K r) (Set.Icc x (x + r)) := fun t ht =>
      (hasDerivAt_g φ K r t
        (hasDerivAt_add_mul_of_iteratedDeriv hr hφ ht)).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo x (x + r), HasDerivAt (g φ K r) (g (deriv φ) K r t) t :=
      fun t ht => hasDerivAt_g φ K r t
        (hasDerivAt_add_mul_of_iteratedDeriv hr hφ (Set.Ioo_subset_Icc_self ht))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (g φ K r) (g (deriv φ) K r)
      (by linarith : x < x + r) hcont hderiv
    have hc1 : x ≤ c := le_of_lt hc.1
    have hc2 : c ≤ x + r := le_of_lt hc.2
    have hgx : g φ (K+1) r x = r * g (deriv φ) K r c := by
      rw [g_succ, hslope, show x + r - x = r by ring]
      field_simp
    have hφ' : ∀ k < K, ∀ t ∈ Set.Icc c (c + K * r),
        HasDerivAt (iteratedDeriv k (deriv φ)) (iteratedDeriv (k + 1) (deriv φ) t) t := by
      intro k hk t ht
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
      apply hφ (k+1) (by omega)
      constructor
      · have : (0:ℝ) ≤ K * r := by positivity
        linarith [ht.1]
      · have := ht.2
        push_cast
        nlinarith [hr, Nat.cast_nonneg (α := ℝ) K]
    obtain ⟨ξ, hξ, hgξ⟩ := ih (deriv φ) c r hr hφ'
    refine ⟨ξ, ?_, ?_⟩
    · constructor
      · linarith [hξ.1]
      · push_cast
        nlinarith [hr, hξ.2]
    · rw [hgx, hgξ, iteratedDeriv_succ']
      ring

end FwdDiff

/-- **Mean value theorem for iterated forward differences.** If `φ` has derivatives of all
orders up to `K` on `[x, x + K r]`, then the `K`-th forward difference of `φ` with step `r > 0`
at `x` equals `r ^ K * φ⁽ᴷ⁾(ξ)` for some `ξ ∈ [x, x + K r]`. -/
theorem exists_fwdDiff_iter_eq (φ : ℝ → ℝ) (K : ℕ) (x r : ℝ) (hr : 0 < r)
    (hφ : ∀ k < K, ∀ t ∈ Set.Icc x (x + K * r),
      HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ t) t) :
    ∃ ξ ∈ Set.Icc x (x + K * r),
      ∑ i ∈ Finset.range (K + 1), (-1 : ℝ) ^ (K - i) * (K.choose i : ℝ) * φ (x + i * r) =
        r ^ K * iteratedDeriv K φ ξ :=
  FwdDiff.main K φ x r hr hφ

end BlockCountsUnitEquation.HIT

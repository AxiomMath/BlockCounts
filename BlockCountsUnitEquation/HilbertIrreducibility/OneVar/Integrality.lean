/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib

/-!
# Integrality of the factors of `p(t₀ + 1/N, Y)`

For `p ∈ ℚ[X][Y]` monic in `Y`, there are `c, D` with: every monic factor `A` of `p(t₀ + 1/N, Y)`
over `ℚ` has `(c N^D)^{deg A - j} A_j ∈ ℤ` for every `j ≤ deg A`.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

/-- If the denominator of a rational number `x` divides `m`, then `m * x` is an integer. -/
theorem integrality_den_mul_int (x : ℚ) (m : ℕ) (h : (x.den : ℕ) ∣ m) :
    ∃ z : ℤ, (m : ℚ) * x = z := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c * x.num, ?_⟩
  have hx : (x.den : ℚ) * x = x.num := by rw [mul_comm, Rat.mul_den_eq_num]
  rw [Nat.cast_mul, show ((x.den : ℚ) * ↑c * x) = ((x.den : ℚ) * x) * ↑c by ring, hx]
  push_cast
  ring

/-- Let `M, N > 0`, let `q ∈ ℚ[X]` and `t₀ ∈ ℚ` be such that `M * t₀` and every `M * q_i` are
integers. Then `M ^ (deg q + 1) * N ^ (deg q) * q(t₀ + 1/N)` is an integer. -/
theorem integrality_lemmaA (M : ℕ) (hM0 : 0 < M) (q : ℚ[X])
    (hM : ∀ i, ∃ z : ℤ, (M : ℚ) * q.coeff i = z)
    (N : ℕ) (hN0 : 0 < N) (t0 : ℚ)
    (ht0 : ∃ z : ℤ, (M : ℚ) * t0 = z) :
    ∃ z : ℤ, (M : ℚ) ^ (q.natDegree + 1) * (N : ℚ) ^ q.natDegree * q.eval (t0 + 1 / N) = z := by
  set r : ℚ := (M : ℚ) * N with hr
  set pt : ℚ := t0 + 1 / N with hpt
  obtain ⟨z0, hz0⟩ := ht0
  have hNne : (N : ℚ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hrpt : r * pt = ((N * z0 + M : ℤ) : ℚ) := by
    rw [hr, hpt]
    push_cast
    field_simp
    linear_combination (N:ℚ) * hz0
  set P : ℚ[X] := C (M : ℚ) * q.scaleRoots r with hP
  have hPint : P ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [hP, Polynomial.coeff_C_mul, Polynomial.coeff_scaleRoots]
    obtain ⟨zi, hzi⟩ := hM i
    refine ⟨zi * (M * N) ^ (q.natDegree - i), ?_⟩
    simp only [Int.coe_castRingHom]
    rw [hr]
    push_cast
    rw [← hzi]
    ring
  rw [Polynomial.mem_lifts] at hPint
  obtain ⟨Q, hQ⟩ := hPint
  have heval : P.eval (r * pt) = ((Q.eval (N * z0 + M) : ℤ) : ℚ) := by
    rw [hrpt, ← hQ, Polynomial.eval_intCast_map]
    simp
  have hsr : P.eval (r * pt) = (M : ℚ) * (r ^ q.natDegree * q.eval pt) := by
    rw [hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.scaleRoots_eval_mul]
  refine ⟨Q.eval (N * z0 + M), ?_⟩
  rw [← heval, hsr, hr, mul_pow]
  ring

/-- A variant of `integrality_lemmaA` with `deg q` replaced by any bound `D ≥ deg q`. -/
theorem exists_int_mul_eval_of_natDegree_le (M : ℕ) (hM0 : 0 < M) (q : ℚ[X])
    (hM : ∀ i, ∃ z : ℤ, (M : ℚ) * q.coeff i = z) (N : ℕ) (hN0 : 0 < N) (t0 : ℚ)
    (ht0 : ∃ z : ℤ, (M : ℚ) * t0 = z) {D : ℕ} (hD : q.natDegree ≤ D) :
    ∃ z : ℤ, (M : ℚ) ^ (D + 1) * (N : ℚ) ^ D * q.eval (t0 + 1 / N) = z := by
  obtain ⟨z, hz⟩ := integrality_lemmaA M hM0 q hM N hN0 t0 ht0
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD
  refine ⟨(M * N) ^ e * z, ?_⟩
  rw [Int.cast_mul, ← hz]
  push_cast
  ring

/-- The denominator of a coefficient of a coefficient of `p ∈ ℚ[X][X]` divides the product of
all such denominators. -/
theorem coeff_coeff_den_dvd_prod (p : ℚ[X][X]) {k i : ℕ} (hk : k ∈ p.support)
    (hi : i ∈ (p.coeff k).support) :
    ((p.coeff k).coeff i).den ∣
      ∏ k ∈ p.support, ∏ i ∈ (p.coeff k).support, ((p.coeff k).coeff i).den :=
  (Finset.dvd_prod_of_mem (fun i' => ((p.coeff k).coeff i').den) hi).trans
    (Finset.dvd_prod_of_mem
      (fun k' => ∏ i' ∈ (p.coeff k').support, ((p.coeff k').coeff i').den) hk)

/-- If `B ∈ ℚ[X]` is monic and every `n * B_k` is an integer, then `B.scaleRoots n` has integer
coefficients. -/
theorem scaleRoots_mem_lifts_of_monic {B : ℚ[X]} (hB : B.Monic) (n : ℕ)
    (h : ∀ k, ∃ z : ℤ, (n : ℚ) * B.coeff k = z) :
    B.scaleRoots (n : ℚ) ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro k
  rw [Polynomial.coeff_scaleRoots]
  by_cases hkn : k ≤ B.natDegree
  · by_cases hkeq : k = B.natDegree
    · subst hkeq
      exact ⟨1, by simp [hB.leadingCoeff]⟩
    · obtain ⟨z, hz⟩ := h k
      refine ⟨z * (n : ℤ) ^ (B.natDegree - k - 1), ?_⟩
      simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      have hpow : (n : ℚ) ^ (B.natDegree - k) = (n : ℚ) * (n : ℚ) ^ (B.natDegree - k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hpow, ← hz]
      ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact ⟨0, by simp⟩

/-- If `A ∣ B` are monic in `ℚ[X]` and `B.scaleRoots L` has integer coefficients, then so does
`A.scaleRoots L` (Gauss's lemma). -/
theorem exists_int_coeff_scaleRoots_of_dvd {A B : ℚ[X]} (hA : A.Monic) (hB : B.Monic)
    (hAB : A ∣ B) (L : ℚ) (hL : B.scaleRoots L ∈ Polynomial.lifts (Int.castRingHom ℚ))
    (j : ℕ) : ∃ z : ℤ, (A.scaleRoots L).coeff j = z := by
  rw [Polynomial.mem_lifts] at hL
  obtain ⟨f, hf⟩ := hL
  have hfmonic : f.Monic :=
    Polynomial.monic_of_injective (f := Int.castRingHom ℚ) Int.cast_injective
      (by rw [hf]; exact (Polynomial.monic_scaleRoots_iff L).2 hB)
  have hdvd : A.scaleRoots L ∣ f.map (algebraMap ℤ ℚ) := by
    obtain ⟨C, hC⟩ := hAB
    have hCm : C.Monic := hA.of_mul_monic_left (by rwa [← hC])
    have hdeg : A.natDegree + C.natDegree = B.natDegree := by
      rw [hC, Polynomial.natDegree_mul hA.ne_zero hCm.ne_zero]
    have hms := Polynomial.mul_scaleRoots A C L
    rw [← hC, hdeg, Nat.sub_self] at hms
    simp only [pow_zero, one_smul] at hms
    rw [show (algebraMap ℤ ℚ) = Int.castRingHom ℚ from rfl, hf, hms]
    exact dvd_mul_right _ _
  have hGauss := integralClosure.mem_lifts_of_monic_of_dvd_map (R := ℤ) ℚ hfmonic
    ((Polynomial.monic_scaleRoots_iff L).2 hA) hdvd
  rw [Polynomial.lifts_iff_coeff_lifts] at hGauss
  obtain ⟨x, hx⟩ := hGauss j
  have hcoe : IsIntegral ℤ ((A.scaleRoots L).coeff j) := by
    rw [← hx]
    exact x.2
  rw [IsIntegrallyClosed.isIntegral_iff] at hcoe
  obtain ⟨z, hz⟩ := hcoe
  exact ⟨z, by rw [← hz]; simp⟩

/-- For `p ∈ ℚ[X][Y]` monic in `Y` and `t₀ ∈ ℚ`, there are `c > 0` and `D` such that for every
`N > 0` and every monic factor `A` of `p(t₀ + 1/N, Y)` over `ℚ`, the number
`(c N^D)^{deg A - j} A_j` is an integer for every `j ≤ deg A`. -/
theorem exists_integral_scaling (p : ℚ[X][X]) (hm : p.Monic) (t0 : ℚ) :
    ∃ c D : ℕ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ A : ℚ[X], A.Monic →
      A ∣ p.map (evalRingHom (t0 + 1 / (N : ℚ))) →
      ∀ j ≤ A.natDegree, ∃ z : ℤ, ((c : ℚ) * (N : ℚ) ^ D) ^ (A.natDegree - j) * A.coeff j = z := by
  set D : ℕ := p.support.sup (fun k => (p.coeff k).natDegree) with hD
  set M : ℕ := t0.den *
    ∏ k ∈ p.support, ∏ i ∈ (p.coeff k).support, ((p.coeff k).coeff i).den with hM
  have hM0 : 0 < M :=
    Nat.mul_pos t0.pos
      (Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => ((p.coeff k).coeff i).pos)
  have ht0 : ∃ z : ℤ, (M : ℚ) * t0 = z :=
    integrality_den_mul_int t0 M (by rw [hM]; exact dvd_mul_right _ _)
  have hcoeff : ∀ k i, ∃ z : ℤ, (M : ℚ) * (p.coeff k).coeff i = z := by
    intro k i
    by_cases hk : k ∈ p.support
    · by_cases hi : i ∈ (p.coeff k).support
      · refine integrality_den_mul_int _ M ?_
        rw [hM]
        exact (coeff_coeff_den_dvd_prod p hk hi).mul_left _
      · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hk]⟩
  refine ⟨M ^ (D + 1), D, pow_pos hM0 _, ?_⟩
  intro N hN A hA hAdvd j hj
  set s : ℚ := t0 + 1 / (N : ℚ) with hs
  set B : ℚ[X] := p.map (evalRingHom s) with hB
  set L : ℚ := (M : ℚ) ^ (D + 1) * (N : ℚ) ^ D with hLdef
  have hBmonic : B.Monic := hm.map (evalRingHom s)
  have hBcoeff : ∀ k, B.coeff k = (p.coeff k).eval s := by
    intro k
    rw [hB, Polynomial.coeff_map, Polynomial.evalRingHom]
    rfl
  have hLB : ∀ k, ∃ z : ℤ, L * B.coeff k = z := by
    intro k
    rw [hBcoeff, hLdef]
    refine exists_int_mul_eval_of_natDegree_le M hM0 (p.coeff k) (hcoeff k) N hN t0 ht0 ?_
    by_cases h : k ∈ p.support
    · exact Finset.le_sup (f := fun k => (p.coeff k).natDegree) h
    · simp [Polynomial.notMem_support_iff.mp h]
  have hLcast : L = ((M ^ (D + 1) * N ^ D : ℕ) : ℚ) := by
    rw [hLdef]
    push_cast
    ring
  have hBsr_lift : B.scaleRoots L ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [hLcast] at hLB ⊢
    exact scaleRoots_mem_lifts_of_monic hBmonic _ hLB
  obtain ⟨z, hz⟩ := exists_int_coeff_scaleRoots_of_dvd hA hBmonic hAdvd L hBsr_lift j
  refine ⟨z, ?_⟩
  rw [← hz, Polynomial.coeff_scaleRoots]
  push_cast
  rw [← hLdef]
  ring

end BlockCountsUnitEquation.HIT

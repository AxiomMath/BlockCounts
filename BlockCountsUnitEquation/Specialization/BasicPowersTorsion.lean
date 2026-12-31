/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Orders of roots of unity in fields of bounded degree

A root of unity in a field of characteristic zero and degree `≤ n` over `ℚ` has order `k` with
`φ(k) ≤ n` (cyclotomic polynomials are irreducible over `ℚ`), hence `k ∣ (2n)!`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

/-- If `φ(k) ≤ n` then `k ∣ (2n)!`: every prime power `p ^ e ∥ k` has
`p ^ (e - 1) (p - 1) ≤ n`, so `p ^ e ≤ 2n`. -/
theorem dvd_factorial_of_totient_le {k n : ℕ} (hk : 0 < k) (h : k.totient ≤ n) :
    k ∣ (2 * n).factorial := by
  refine (Nat.factorization_prime_le_iff_dvd hk.ne' (Nat.factorial_ne_zero _)).mp fun p hp => ?_
  set e := k.factorization p with he
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · simp [h0]
  have hpe : p ^ e ∣ k := Nat.ordProj_dvd k p
  have htot : p ^ (e - 1) * (p - 1) ≤ n := by
    have := Nat.totient_dvd_of_dvd hpe
    rw [Nat.totient_prime_pow hp hpos] at this
    exact (Nat.le_of_dvd (Nat.totient_pos.mpr hk) this).trans h
  have hp2 := hp.two_le
  have hle : p ^ e ≤ 2 * n := by
    have : p ^ e = p ^ (e - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    rw [this]
    calc p ^ (e - 1) * p ≤ p ^ (e - 1) * (2 * (p - 1)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (p ^ (e - 1) * (p - 1)) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left _ htot
  exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
    (Nat.dvd_factorial (pow_pos hp.pos _) hle)

/-- A root of unity in a field of characteristic zero of degree `≤ n` over `ℚ` is a
`(2n)!`-th root of unity. -/
theorem pow_factorial_eq_one_of_pow_eq_one {K : Type*} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] {n : ℕ} (hK : Module.finrank ℚ K ≤ n) {ζ : K} {M : ℕ} (hM : 0 < M)
    (hζ : ζ ^ M = 1) : ζ ^ (2 * n).factorial = 1 := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨M, hM, hζ⟩
  have hk : 0 < orderOf ζ := hfin.orderOf_pos
  have hprim : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
  have hdeg : (orderOf ζ).totient ≤ n := by
    rw [← Polynomial.natDegree_cyclotomic (orderOf ζ) ℚ,
      Polynomial.cyclotomic_eq_minpoly_rat hprim hk]
    exact (minpoly.natDegree_le ζ).trans hK
  exact orderOf_dvd_iff_pow_eq_one.mp (dvd_factorial_of_totient_le hk hdeg)

end BlockCountsUnitEquation

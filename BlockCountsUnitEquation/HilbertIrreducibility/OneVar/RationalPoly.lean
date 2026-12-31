/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib

/-!
# Rational polynomials, polynomial power series, and the polynomial case

* A complex polynomial of degree `< L` rational at `L` distinct rationals has rational
  coefficients.
* A power series with vanishing coefficients beyond `m` sums to a polynomial on its ball.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

set_option maxHeartbeats 1000000 in
/-- A complex polynomial whose degree is less than the cardinality of a finite set `s` of
rationals, and which takes rational values at each point of `s`, has rational coefficients. -/
theorem exists_rat_poly_of_eval_rat (P : ℂ[X]) (s : Finset ℚ) (hdeg : P.natDegree < s.card)
    (hval : ∀ q ∈ s, ∃ w : ℚ, P.eval (q : ℂ) = w) :
    ∃ P' : ℚ[X], P = P'.map (algebraMap ℚ ℂ) := by
  classical
  choose! r hr using hval
  have hinj : Set.InjOn (fun q : ℚ => (algebraMap ℚ ℂ) q) (s : Set ℚ) := by
    intro a _ b _ h
    simp only at h
    exact_mod_cast h
  have hinjQ : Set.InjOn (fun q : ℚ => q) (s : Set ℚ) := fun a _ b _ h => h
  let P' : ℚ[X] := Lagrange.interpolate s (fun q => q) r
  have hdegP : P.degree < (s.card : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hdeg)
  have hevalP : ∀ q ∈ s, P.eval ((fun q : ℚ => (algebraMap ℚ ℂ) q) q)
      = (fun q : ℚ => (algebraMap ℚ ℂ) (r q)) q := by
    intro q hq
    simp only
    exact hr q hq
  have hP : P = Lagrange.interpolate s (fun q : ℚ => (algebraMap ℚ ℂ) q)
      (fun q : ℚ => (algebraMap ℚ ℂ) (r q)) :=
    Lagrange.eq_interpolate_of_eval_eq (fun q : ℚ => (algebraMap ℚ ℂ) (r q)) hinj hdegP hevalP
  have hdegM : (P'.map (algebraMap ℚ ℂ)).degree < (s.card : WithBot ℕ) := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
    exact Lagrange.degree_interpolate_lt (s := s) (v := fun q : ℚ => q) r hinjQ
  have hevalM : ∀ q ∈ s, (P'.map (algebraMap ℚ ℂ)).eval ((fun q : ℚ => (algebraMap ℚ ℂ) q) q)
      = (fun q : ℚ => (algebraMap ℚ ℂ) (r q)) q := by
    intro q hq
    rw [Polynomial.eval_map_apply]
    simp only
    have : P'.eval q = r q :=
      Lagrange.eval_interpolate_at_node (s := s) (v := fun q : ℚ => q) (i := q) r hinjQ hq
    rw [this]
  have hPmap : (P'.map (algebraMap ℚ ℂ))
      = Lagrange.interpolate s (fun q : ℚ => (algebraMap ℚ ℂ) q)
          (fun q : ℚ => (algebraMap ℚ ℂ) (r q)) :=
    Lagrange.eq_interpolate_of_eval_eq (fun q : ℚ => (algebraMap ℚ ℂ) (r q)) hinj hdegM hevalM
  refine ⟨P', ?_⟩
  rw [hP, hPmap]

/-- If `h` has power series `pS` on the ball of radius `ρ` about `0`, and the coefficients of
`pS` vanish beyond degree `m`, then on that ball `h` equals the polynomial function
`u ↦ ∑ l ∈ Finset.range (m + 1), pS.coeff l * u ^ l`. -/
theorem eq_sum_of_coeff_eq_zero {h : ℂ → ℂ} {pS : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ENNReal} (hh : HasFPowerSeriesOnBall h pS 0 ρ) (m : ℕ)
    (hz : ∀ l, m < l → pS.coeff l = 0) :
    ∀ u ∈ Metric.eball (0 : ℂ) ρ, h u = ∑ l ∈ Finset.range (m + 1), pS.coeff l * u ^ l := by
  intro u hu
  have hsum : h u = pS.sum u := by
    have := hh.sum hu
    simpa using this
  have hfin : ∀ k, m + 1 ≤ k → pS k = 0 := by
    intro k hk
    rw [← FormalMultilinearSeries.coeff_eq_zero]
    exact hz k (by omega)
  rw [hsum, pS.sum_of_finite hfin u]
  rw [FormalMultilinearSeries.partialSum]
  apply Finset.sum_congr rfl
  intro l _
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  rw [smul_eq_mul, mul_comm]

end BlockCountsUnitEquation.HIT

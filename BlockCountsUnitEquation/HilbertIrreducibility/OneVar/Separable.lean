/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib

/-!
# Separable specializations

An irreducible `p ∈ ℚ[X][Y]` of positive `Y`-degree is separable over `ℚ(X)`, so `p(t, Y)` is
separable for all `t` off the zeros of one nonzero `c ∈ ℚ[X]`.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

/-- If `p ∈ ℚ[X][Y]` is irreducible of positive degree in `Y`, then there is a nonzero `c ∈ ℚ[X]`
such that the specialization `p(t, Y) ∈ ℚ[Y]` is separable for every `t ∈ ℚ` with `c(t) ≠ 0`. -/
theorem exists_ne_zero_separable_map (p : ℚ[X][X]) (hp : Irreducible p) (hdeg : 0 < p.natDegree) :
    ∃ c : ℚ[X], c ≠ 0 ∧ ∀ t : ℚ, c.eval t ≠ 0 → (p.map (evalRingHom t)).Separable := by
  set K := FractionRing ℚ[X]
  set φ : ℚ[X] →+* K := algebraMap ℚ[X] K
  have hφinj : Function.Injective φ := IsFractionRing.injective ℚ[X] K
  have hcopK : IsCoprime (p.map φ) (derivative (p.map φ)) :=
    (separable_def _).mp
      ((hp.isPrimitive hdeg.ne').irreducible_iff_irreducible_map_fraction_map.mp hp).separable
  set m := p.natDegree
  set n := (derivative p).natDegree
  have hderiv_map : derivative (p.map φ) = (derivative p).map φ := derivative_map p φ
  have hdegp : (p.map φ).natDegree = m := natDegree_map_eq_of_injective hφinj p
  have hdegd : (derivative (p.map φ)).natDegree = n := by
    rw [hderiv_map, natDegree_map_eq_of_injective hφinj]
  have hresK0 : resultant (p.map φ) (derivative (p.map φ)) ≠ 0 :=
    resultant_ne_zero _ _ hcopK
  rw [hdegp, hdegd] at hresK0
  have hresQ : resultant p (derivative p) m n ≠ 0 := fun hc => hresK0 <| by
    have := resultant_map_map p (derivative p) m n φ
    rwa [hc, map_zero, ← hderiv_map] at this
  refine ⟨p.leadingCoeff * (derivative p).leadingCoeff * resultant p (derivative p) m n, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 hp.ne_zero)
      (leadingCoeff_ne_zero.2 fun hz => hdeg.ne' (derivative_eq_zero.mp hz))) hresQ
  · intro t ht
    set ψ : ℚ[X] →+* ℚ := evalRingHom t
    rw [eval_mul, eval_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ht
    obtain ⟨⟨hlcp, hlcd⟩, hres⟩ := ht
    have hψlcp : ψ p.leadingCoeff ≠ 0 := hlcp
    have hψhlcd : ψ (derivative p).leadingCoeff ≠ 0 := hlcd
    have hψres : ψ (resultant p (derivative p) m n) ≠ 0 := hres
    have hdp : (p.map ψ).natDegree = m :=
      (natDegree_map_eq_iff).mpr (Or.inl hψlcp)
    have hdd : (derivative (p.map ψ)).natDegree = n := by
      rw [derivative_map p ψ]
      exact (natDegree_map_eq_iff).mpr (Or.inl hψhlcd)
    have hne : resultant (p.map ψ) (derivative (p.map ψ)) ≠ 0 := by
      rw [hdp, hdd, derivative_map p ψ, resultant_map_map p (derivative p) m n ψ]
      exact hψres
    have hmapne : p.map ψ ≠ 0 := fun hz => hdeg.ne' (hdp.symm.trans (by simp [hz]))
    refine (separable_def _).mpr ?_
    by_contra hnc
    exact hne (resultant_eq_zero_iff.mpr ⟨Or.inl hmapne, hnc⟩)

end BlockCountsUnitEquation.HIT

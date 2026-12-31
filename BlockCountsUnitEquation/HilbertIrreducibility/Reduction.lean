/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.HilbertIrreducibility.Kronecker
public import BlockCountsUnitEquation.ExternalInputs.HilbertIrreducibility

/-!
# Hilbert irreducibility in several parameters

Assuming Hilbert irreducibility in two variables (`TwoVar`), the statement `Mv n` holds for every
number `n` of parameters, by induction on `n` specializing one parameter at a time. Hilbert's
irreducibility theorem over `ℚ` (`HilbertIrreducibility`) follows from `Mv` by Gauss's lemma,
replacing each polynomial by its primitive part.

## Main results

* `mv`: `TwoVar` implies `Mv n` for every `n : ℕ`.
* `hilbertIrreducibility_of_mv`: if `Mv n` holds for every `n`, then `HilbertIrreducibility`
  holds.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

/-- Evaluating `spec0 b f` at `q` equals evaluating `f` at `Fin.cons b q`. -/
theorem eval_spec0 {n : ℕ} (b : ℚ) (q : Fin n → ℚ) (f : MvPolynomial (Fin (n + 1)) ℚ) :
    MvPolynomial.eval q (spec0 b f) = MvPolynomial.eval (Fin.cons b q) f := by
  change MvPolynomial.eval q (MvPolynomial.aeval (Fin.cons (MvPolynomial.C b) MvPolynomial.X :
      Fin (n + 1) → MvPolynomial (Fin n) ℚ) f) = _
  rw [MvPolynomial.aeval_def]
  rw [MvPolynomial.eval₂_comp_left (MvPolynomial.eval q)
    (algebraMap ℚ (MvPolynomial (Fin n) ℚ)) (Fin.cons (MvPolynomial.C b) MvPolynomial.X) f]
  congr 1
  · ext c
    simp
  · rw [Fin.comp_cons]
    congr 1
    · simp
    · ext j
      simp


/-- Hilbert irreducibility with no parameters, `Mv 0`, holds. -/
theorem mv_zero : Mv 0 := by
  intro P g hg hP
  have hq : (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℚ)) =
      (MvPolynomial.isEmptyRingEquiv ℚ (Fin 0) : MvPolynomial (Fin 0) ℚ →+* ℚ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [map_C, MvPolynomial.eval_C, RingEquiv.coe_toRingHom]
      rw [MvPolynomial.isEmptyRingEquiv_eq_coeff_zero, MvPolynomial.coeff_C]
      simp
    · intro i
      exact i.elim0
  refine ⟨Fin.elim0, ?_, ?_⟩
  · rw [hq, Polynomial.map_ne_zero_iff (MvPolynomial.isEmptyRingEquiv ℚ (Fin 0)).injective]
    exact hg
  · intro p hp
    have hirr := (hP p hp).1
    rw [hq]
    have h := Irreducible.map
      (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv ℚ (Fin 0))).toMulEquiv hirr
    have he : (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv ℚ (Fin 0))).toMulEquiv p
        = Polynomial.map (MvPolynomial.isEmptyRingEquiv ℚ (Fin 0)) p := rfl
    rwa [he] at h

/-- Mapping the coefficients of `f` through `spec0 b` and then evaluating at `q` equals
evaluating the coefficients of `f` at `Fin.cons b q`. -/
theorem red_map_spec0_map_eval {n : ℕ} (b : ℚ) (q : Fin n → ℚ)
    (f : (MvPolynomial (Fin (n + 1)) ℚ)[X]) :
    (f.map (spec0 b).toRingHom).map (MvPolynomial.eval q) =
      f.map (MvPolynomial.eval (Fin.cons b q)) := by
  rw [Polynomial.map_map]
  congr 1
  ext f
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact eval_spec0 b q _
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact eval_spec0 b q _

/-- Assuming `TwoVar`, `Mv n` implies `Mv (n + 1)`. -/
theorem mv_succ (hA : TwoVar) (n : ℕ) (h : Mv n) : Mv (n + 1) := by
  intro P g hg hP
  obtain ⟨b, hgb, hPb⟩ := kronecker_step hA n P g hg hP
  obtain ⟨q', hq'g, hq'P⟩ := h (P.image (·.map (spec0 b).toRingHom))
    (g.map (spec0 b).toRingHom) hgb (by
      simp only [Finset.mem_image, forall_exists_index, and_imp]
      rintro _ p hp rfl
      exact hPb p hp)
  refine ⟨Fin.cons b q', ?_, fun p hp => ?_⟩
  · rw [← red_map_spec0_map_eval]; exact hq'g
  · rw [← red_map_spec0_map_eval]
    exact hq'P _ (Finset.mem_image_of_mem _ hp)

/-- Assuming `TwoVar`, `Mv n` holds for every `n`. -/
theorem mv (hA : TwoVar) : ∀ n, Mv n
  | 0 => mv_zero
  | n + 1 => mv_succ hA n (mv hA n)

/-- If `Mv n` holds for every `n`, then `HilbertIrreducibility` holds. -/
theorem hilbertIrreducibility_of_mv (h : ∀ n, Mv n) : HilbertIrreducibility := by
  intro m P g hg hP
  letI : NormalizationMonoid (MvPolynomial (Fin m) ℚ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  letI : NormalizedGCDMonoid (MvPolynomial (Fin m) ℚ) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  have hinj := IsFractionRing.injective (MvPolynomial (Fin m) ℚ)
    (FractionRing (MvPolynomial (Fin m) ℚ))
  have hne : ∀ p ∈ P, p ≠ 0 := by
    rintro p hp rfl
    have := hP 0 hp
    rw [Polynomial.map_zero] at this
    exact not_irreducible_zero this
  have hcont : ∀ p ∈ P, p.content ≠ 0 := fun p hp =>
    Polynomial.content_eq_zero_iff.not.mpr (hne p hp)
  have hprim : ∀ p ∈ P, Irreducible p.primPart ∧ 0 < p.primPart.natDegree := by
    intro p hp
    have hirr := hP p hp
    refine ⟨?_, ?_⟩
    · rw [(Polynomial.isPrimitive_primPart p).irreducible_iff_irreducible_map_fraction_map
        (K := FractionRing (MvPolynomial (Fin m) ℚ))]
      rw [Polynomial.eq_C_content_mul_primPart p, Polynomial.map_mul, Polynomial.map_C] at hirr
      refine (irreducible_isUnit_mul ?_).mp hirr
      refine Polynomial.isUnit_C.mpr (Ne.isUnit ?_)
      exact (map_ne_zero_iff _ hinj).mpr (hcont p hp)
    · rw [Polynomial.natDegree_primPart]
      have := Polynomial.natDegree_pos_iff_degree_pos.mpr
        (Polynomial.degree_pos_of_irreducible hirr)
      rwa [Polynomial.natDegree_map_eq_of_injective hinj] at this
  obtain ⟨q, hqg, hqP⟩ := h m (P.image Polynomial.primPart)
    (Polynomial.C (g * ∏ p ∈ P, p.content))
    (Polynomial.C_ne_zero.mpr (mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr hcont)))
    (by
      simp only [Finset.mem_image, forall_exists_index, and_imp]
      rintro _ p hp rfl
      exact hprim p hp)
  rw [Polynomial.map_C, Ne, Polynomial.C_eq_zero, map_mul, map_prod] at hqg
  have hqg' := mul_ne_zero_iff.mp hqg
  refine ⟨q, hqg'.1, fun p hp => ?_⟩
  rw [Polynomial.eq_C_content_mul_primPart p, Polynomial.map_mul, Polynomial.map_C]
  refine (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (Ne.isUnit ?_))).mpr
    (hqP _ (Finset.mem_image_of_mem _ hp))
  exact Finset.prod_ne_zero_iff.mp hqg'.2 p hp

end BlockCountsUnitEquation.HIT

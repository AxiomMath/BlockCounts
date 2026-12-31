/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.HilbertIrreducibility.Defs
public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.VanDerWaerden
public import BlockCountsUnitEquation.HilbertIrreducibility.OneVar.Core

/-!
# Hilbert irreducibility in two variables

Hilbert irreducibility for finitely many irreducible polynomials in `ℚ[X][Y]` of positive
`Y`-degree: there is a rational specialization `X ↦ b`, avoiding the zeros of a given nonzero
`g ∈ ℚ[X]`, at which all of them remain irreducible.

## Main results

* `monicTwoVar`: Hilbert irreducibility in two variables for polynomials monic in `Y`.
* `twoVar_of_monicTwoVar`: The monic case of Hilbert irreducibility in two variables implies the
  general case.
* `twoVar`: Hilbert irreducibility in two variables.
-/

@[expose] public section

open Polynomial

namespace BlockCountsUnitEquation.HIT

/-- Over a field, scaling the roots by a nonzero scalar preserves irreducibility. -/
theorem twoVar_irreducible_scaleRoots {K : Type*} [Field K] {r : K[X]} (hr : Irreducible r)
    {s : K} (hs : s ≠ 0) : Irreducible (r.scaleRoots s) := by
  have hback : ∀ f : K[X], (f.scaleRoots s).scaleRoots s⁻¹ = f := fun f => by
    rw [← scaleRoots_mul, mul_inv_cancel₀ hs, scaleRoots_one]
  refine ⟨fun hu => hr.not_isUnit ?_, fun f g hfg => ?_⟩
  · rw [isUnit_iff_degree_eq_zero, degree_scaleRoots] at hu
    exact isUnit_iff_degree_eq_zero.mpr hu
  · have h := hback r
    rw [hfg, mul_scaleRoots_of_noZeroDivisors] at h
    rcases hr.isUnit_or_isUnit h.symm with h1 | h1
    · left
      rw [isUnit_iff_degree_eq_zero, degree_scaleRoots] at h1
      exact isUnit_iff_degree_eq_zero.mpr h1
    · right
      rw [isUnit_iff_degree_eq_zero, degree_scaleRoots] at h1
      exact isUnit_iff_degree_eq_zero.mpr h1

/-- Over a field, a polynomial is irreducible iff its integral normalization is. -/
theorem twoVar_irreducible_integralNormalization_iff {K : Type*} [Field K] {r : K[X]}
    (hr : r ≠ 0) : Irreducible r.integralNormalization ↔ Irreducible r := by
  have hlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr
  rw [← irreducible_mul_isUnit (isUnit_C.mpr hlc.isUnit), integralNormalization_mul_C_leadingCoeff]
  refine ⟨fun h => ?_, fun h => twoVar_irreducible_scaleRoots h hlc⟩
  have := twoVar_irreducible_scaleRoots h (inv_ne_zero hlc)
  rwa [← scaleRoots_mul, mul_inv_cancel₀ hlc, scaleRoots_one] at this

/-- Hilbert irreducibility in two variables for polynomials monic in `Y`: finitely many monic
irreducible `p ∈ ℚ[X][Y]` of positive `Y`-degree have a common specialization `X ↦ b` at which all
stay irreducible, with `g.eval b ≠ 0` for a given nonzero `g`. -/
theorem monicTwoVar : MonicTwoVar := by
  intro P g hg hP
  have hc : ∀ p : P, ∃ c : ℚ[X], c ≠ 0 ∧ ∀ t0 : ℚ, c.eval t0 ≠ 0 →
      ∃ (ι : Type) (_ : Fintype ι) (Q : ι → ℕ → Prop) (L X0 : ι → ℕ) (N1 : ℕ),
        (∀ i x r, 0 < r → r ≤ x → X0 i ≤ x → ¬ ∀ j < L i, Q i (x + j * r)) ∧
        ∀ N : ℕ, N1 ≤ N → ¬ Irreducible ((p : ℚ[X][X]).map (evalRingHom (t0 + 1 / (N : ℚ)))) →
          ∃ i, Q i N := fun p =>
    reducible_spec_covered p (hP p p.2).1 (hP p p.2).2.1 (hP p p.2).2.2
  choose c hc0 hcov using hc
  set C : ℚ[X] := ∏ p : P, c p with hC
  have hC0 : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hc0 p
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset C.roots.toFinset
  have hct0 : ∀ p : P, (c p).eval t0 ≠ 0 := by
    have : C.eval t0 ≠ 0 := by
      intro h
      exact ht0 (Multiset.mem_toFinset.mpr ((mem_roots hC0).mpr h))
    rw [hC, eval_prod] at this
    exact fun p => (Finset.prod_ne_zero_iff.mp this) p (Finset.mem_univ _)
  have hd := fun p => hcov p t0 (hct0 p)
  choose ι hι Q L X0 N1 hQ hN1 using hd
  have hfin : {N : ℕ | g.eval (t0 + 1 / (N : ℚ)) = 0}.Finite := by
    have hinj : Function.Injective (fun N : ℕ => t0 + 1 / (N : ℚ)) := by
      intro m n h
      simp only [one_div, add_right_inj, inv_inj, Nat.cast_inj] at h
      exact h
    refine ((g.roots.toFinset : Set ℚ).toFinite.preimage hinj.injOn).subset ?_
    intro N hN
    simp only [Set.mem_ofPred_eq] at hN
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots hg).mpr hN
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have : ∀ p, Fintype (ι p) := hι
  obtain ⟨N, hN0, hN⟩ := exists_forall_not_of_noAP (ι := Σ p : P, ι p)
    (fun i => Q i.1 i.2) (fun i => L i.1 i.2) (fun i => X0 i.1 i.2)
    (fun i x r hr hrx hx => hQ i.1 i.2 x r hr hrx hx)
    (max (M + 1) (Finset.univ.sup N1))
  refine ⟨t0 + 1 / (N : ℚ), ?_, fun p hp => ?_⟩
  · intro h
    have := hM h
    have := le_of_max_le_left hN0
    omega
  · by_contra hirr
    have hle : N1 ⟨p, hp⟩ ≤ N :=
      le_trans (Finset.le_sup (Finset.mem_univ _)) (le_of_max_le_right hN0)
    obtain ⟨i, hi⟩ := hN1 ⟨p, hp⟩ N hle hirr
    exact hN ⟨⟨p, hp⟩, i⟩ hi

/-- Hilbert irreducibility in two variables for polynomials monic in `Y` implies it for all
irreducible polynomials in `ℚ[X][Y]` of positive `Y`-degree. -/
theorem twoVar_of_monicTwoVar (h : MonicTwoVar) : TwoVar := by
  intro P g hg hP
  have hp0 : ∀ p ∈ P, p ≠ 0 := fun p hp h0 => by
    have := (hP p hp).2; rw [h0] at this; simp at this
  set g' : ℚ[X] := g * ∏ p ∈ P, p.leadingCoeff with hg'
  have hg'0 : g' ≠ 0 :=
    mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr fun p hp => leadingCoeff_ne_zero.mpr (hp0 p hp))
  have hQ : ∀ q ∈ P.image integralNormalization, q.Monic ∧ Irreducible q ∧ 0 < q.natDegree := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hmon := monic_integralNormalization (hp0 p hp)
    refine ⟨hmon, ?_, by rw [natDegree_integralNormalization]; exact (hP p hp).2⟩
    rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := FractionRing ℚ[X])]
    have hprim := (hP p hp).1.isPrimitive (hP p hp).2.ne'
    have hirrK := (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing ℚ[X])).mp (hP p hp).1
    have hlc : algebraMap ℚ[X] (FractionRing ℚ[X]) p.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (leadingCoeff_ne_zero.mpr (hp0 p hp))
    rw [← integralNormalization_map _ _ hlc]
    refine (twoVar_irreducible_integralNormalization_iff ?_).mpr hirrK
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).mpr (hp0 p hp)
  obtain ⟨b, hb, hbP⟩ := h _ g' hg'0 hQ
  rw [hg', eval_mul, eval_prod] at hb
  have hgb := left_ne_zero_of_mul hb
  have hlcb := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hb)
  refine ⟨b, hgb, fun p hp => ?_⟩
  have hq := hbP _ (Finset.mem_image_of_mem _ hp)
  have hlc : evalRingHom b p.leadingCoeff ≠ 0 := by
    rw [coe_evalRingHom]; exact hlcb p hp
  rw [← integralNormalization_map _ _ hlc] at hq
  have hne : p.map (evalRingHom b) ≠ 0 := by
    intro h0
    have := congrArg leadingCoeff h0
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc, leadingCoeff_zero] at this
    exact hlc this
  exact (twoVar_irreducible_integralNormalization_iff hne).mp hq

/-- Hilbert irreducibility in two variables: finitely many irreducible `p ∈ ℚ[X][Y]` of positive
`Y`-degree have a common specialization `X ↦ b` at which all stay irreducible, with
`g.eval b ≠ 0` for a given nonzero `g`. -/
theorem twoVar : TwoVar := twoVar_of_monicTwoVar monicTwoVar

end BlockCountsUnitEquation.HIT

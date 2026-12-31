/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.ExternalInputs.HilbertIrreducibility
public import BlockCountsUnitEquation.Specialization.BasicHilbert
public import BlockCountsUnitEquation.Specialization.BasicPowers
public import BlockCountsUnitEquation.Specialization.BasicLattice
public import BlockCountsUnitEquation.Reduction.Heights
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.KummerPolynomial

/-!
# Specializing a multiplicative group (Report 3, Lemma 3.1)

Let `R` be a finitely generated domain over `ℚ` and `Λ ≤ Rˣ` finitely generated. Elements of `Λ`
independent modulo torsion stay independent modulo `ℓ`-th powers in `L = Frac R` for all large
primes `ℓ` (divisors on a normal projective model; `S`-units of the constant field). By the Kummer
criterion `X^ℓ − z` is irreducible over `L`, and Hilbert irreducibility specializes `t` to a
rational point, mapping `R` to a number field `k` with `[k : ℚ] = [L : ℚ(t)] < ℓ − 1` (so `k` has
no primitive `ℓ`-th root of unity) and keeping each `τ z` a non-`ℓ`-th power. Then `τ` is
injective modulo torsion on `Λ`, so it compares heights with lattice norms.
-/

@[expose] public section

namespace BlockCountsUnitEquation

/-- **Independence modulo `ℓ`-th powers.** Units `v₁, …, v_b` of `R` independent modulo torsion
stay independent modulo `ℓ`-th powers of `Frac R` for all large primes `ℓ`: no
`v^ν = ∏ vᵢ ^ νᵢ`, `0 ≠ ν ∈ {0, …, ℓ − 1}^b`, is an `ℓ`-th power in `Frac R`. -/
theorem exists_forall_prime_ne_pow {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] {b : ℕ} (v : Fin b → Rˣ)
    (hv : ∀ n : Fin b → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ i, v i ^ n i) ^ m = 1) → n = 0) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ₀ ≤ ℓ → ∀ ν : Fin b → ℕ, (∀ i, ν i < ℓ) → ν ≠ 0 →
      ∀ y : FractionRing R, y ^ ℓ ≠ algebraMap R (FractionRing R) ((∏ i, v i ^ ν i : Rˣ) : R) :=
  exists_forall_prime_ne_pow_aux v hv

/-- **The Hilbert-irreducibility step.** For all large primes `ℓ` and every finite set `Z` of
elements that are not `ℓ`-th powers in `Frac R`, there is a ring map `τ` from `R` to a number field
`k` without nontrivial `ℓ`-th roots of unity such that no `τ z`, `z ∈ Z`, is an `ℓ`-th power. -/
theorem exists_specialization_ne_pow (hHIT : HilbertIrreducibility) (R : Type) [CommRing R]
    [IsDomain R] [Algebra ℚ R] [Algebra.FiniteType ℚ R] :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ₀ ≤ ℓ → ∀ Z : Finset R,
      (∀ z ∈ Z, ∀ y : FractionRing R, y ^ ℓ ≠ algebraMap R (FractionRing R) z) →
      ∃ (k : Type) (_ : Field k) (_ : NumberField k) (τ : R →+* k),
        (∀ z ∈ Z, ∀ y : k, y ^ ℓ ≠ τ z) ∧ ∀ ζ : k, ζ ^ ℓ = 1 → ζ = 1 :=
  exists_specialization_ne_pow_aux hHIT R

/-- **Lemma 3.1** (specializing a multiplicative group). For a finitely generated domain `R` over
`ℚ` and a finitely generated `Λ ≤ Rˣ` there is a ring map `τ` to a number field with
`h(τ x) ≍ ‖[x]‖₁` on `Λ`. -/
theorem exists_isHeightComparable (hHIT : HilbertIrreducibility) (R : Type) [CommRing R]
    [IsDomain R] [Algebra ℚ R] [Algebra.FiniteType ℚ R] (Λ : Subgroup Rˣ) (hΛ : Λ.FG) :
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (τ : R →+* k), IsHeightComparable τ Λ := by
  classical
  have : Group.FG Λ := (Group.fg_iff_subgroup_fg Λ).mpr hΛ
  obtain ⟨b, v, hv, hdec⟩ := exists_independent_mul_isOfFinOrder (G := Λ)
  have hcoe : ∀ n : Fin b → ℤ, ((∏ i, v i ^ n i : Λ) : Rˣ) = ∏ i, (v i : Rˣ) ^ n i := by
    simp
  have hcoeN : ∀ ν : Fin b → ℕ, ((∏ i, v i ^ ν i : Λ) : Rˣ) = ∏ i, (v i : Rˣ) ^ ν i := by
    simp
  obtain ⟨ℓ₁, h₁⟩ := exists_forall_prime_ne_pow (fun i => (v i : Rˣ)) fun n ⟨m, hm, h⟩ =>
    hv n ⟨m, hm, Subtype.ext (by simpa [hcoe] using h)⟩
  obtain ⟨ℓ₂, h₂⟩ := exists_specialization_ne_pow hHIT R
  obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (max ℓ₁ ℓ₂)
  let Z : Finset R := ((Finset.univ : Finset (Fin b → Fin ℓ)).filter
      (fun ν => (fun i => (ν i : ℕ)) ≠ 0)).image
    fun ν => ((∏ i, (v i : Rˣ) ^ (ν i : ℕ) : Rˣ) : R)
  have hZ : ∀ z ∈ Z, ∀ y : FractionRing R, y ^ ℓ ≠ algebraMap R (FractionRing R) z := by
    intro z hz
    simp only [Z, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨ν, hν, rfl⟩ := hz
    exact h₁ ℓ hℓ (le_of_max_le_left hle) (fun i => (ν i : ℕ)) (fun i => (ν i).isLt) hν
  obtain ⟨k, _, _, τ, hτZ, hroot⟩ := h₂ ℓ hℓ (le_of_max_le_right hle) Z hZ
  refine ⟨k, inferInstance, inferInstance, τ, isHeightComparable_of_pow_eq_one τ Λ ?_⟩
  intro x n hn hx
  let φ : Λ →* kˣ := (Units.map τ.toMonoidHom).comp Λ.subtype
  have hφ : ∀ y : Λ, ((φ y : kˣ) : k) = τ ((y : Rˣ) : R) := fun _ => rfl
  obtain ⟨a, ha⟩ := hdec x
  have hroot' : ∀ ζ : kˣ, ζ ^ ℓ = 1 → ζ = 1 := fun ζ h =>
    Units.ext (hroot ζ (by simpa using congrArg Units.val h))
  have hw : ∀ ν : Fin b → ℕ, (∀ i, ν i < ℓ) → ν ≠ 0 →
      ∀ y : kˣ, y ^ ℓ ≠ ∏ i, φ (v i) ^ ν i := by
    intro ν hνl hν y hy
    have hz : ((∏ i, (v i : Rˣ) ^ ν i : Rˣ) : R) ∈ Z := by
      simp only [Z, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun i => ⟨ν i, hνl i⟩, hν, rfl⟩
    apply hτZ _ hz (y : k)
    rw [← hcoeN, ← hφ, map_prod]
    simpa using congrArg Units.val hy
  have hφx : IsOfFinOrder (φ x) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, Units.ext (by simpa [hφ] using hx)⟩
  have hfin : IsOfFinOrder (∏ i, φ (v i) ^ a i) := by
    have : ∏ i, φ (v i) ^ a i = (φ (x * (∏ i, v i ^ a i)⁻¹))⁻¹ * φ x := by
      simp [map_prod, map_zpow]
    rw [this]
    exact (φ.isOfFinOrder ha).inv.mul hφx
  have ha0 := eq_zero_of_isOfFinOrder_prod_zpow hℓ hroot' (fun i => φ (v i)) hw a hfin
  rw [CommGroup.mem_torsion]
  simpa [ha0] using ha

/-- Over any field, Hilbert irreducibility gives height-comparing specializations (Lemma 3.1 for
the finitely generated subalgebras of finite extensions, which are domains). -/
theorem hasHeightSpecializations (hHIT : HilbertIrreducibility) (K : Type) [Field K] :
    HasHeightSpecializations K := by
  intro E _ _ _ _ R hR Λ hΛ
  have : Algebra.FiniteType ℚ R := Subalgebra.fg_iff_finiteType R |>.mp hR
  exact exists_isHeightComparable hHIT R Λ hΛ

end BlockCountsUnitEquation

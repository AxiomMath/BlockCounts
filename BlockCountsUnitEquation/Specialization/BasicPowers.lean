/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Specialization.BasicPowersArith
public import BlockCountsUnitEquation.Specialization.BasicPowersFamily

/-!
# Independence modulo `ℓ`-th powers for large primes `ℓ`

Units `v₁, …, v_b` of a finitely generated `ℚ`-domain `R`, independent modulo torsion, stay
independent modulo `ℓ`-th powers of `Frac R` for every large prime `ℓ`.

The argument (replacing the report's divisors on a normal projective model): Noether-normalize
`R` over `A = ℚ[t]` with a primitive element `θ` integral over `A`, and specialize the integral
closure `T` of `A` in `Frac R` at the rational points `q` with `Δ(q) ≠ 0` into number fields
`k_q ⊆ ℂ` of degree `≤ [Frac R : Frac A]` (`exists_separating_specializations`). These maps
separate the points of `T`. An element `w ∈ Rˣ` sent to a root of unity at every such point
therefore satisfies `w ^ N = 1` (orders bounded by the degree), so finitely many points are
jointly injective modulo torsion on `⟨v⟩`. If `y ^ ℓ = v ^ ν` with `0 ≤ νᵢ < ℓ`, then `y ∈ T`
and its images have height `≤ ∑ᵢ h(vᵢ(q))`, a bound independent of `ℓ` (Northcott); two primes
sharing the same images would force `ℓ' ν = ℓ ν'`, impossible
(`exists_forall_prime_ne_pow_of_separating`).
-/

@[expose] public section

namespace BlockCountsUnitEquation

/-- The statement of `exists_forall_prime_ne_pow` (Report 3, proof of Lemma 3.1, first step). -/
theorem exists_forall_prime_ne_pow_aux {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] {b : ℕ} (v : Fin b → Rˣ)
    (hv : ∀ n : Fin b → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ i, v i ^ n i) ^ m = 1) → n = 0) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ₀ ≤ ℓ → ∀ ν : Fin b → ℕ, (∀ i, ν i < ℓ) → ν ≠ 0 →
      ∀ y : FractionRing R, y ^ ℓ ≠ algebraMap R (FractionRing R) ((∏ i, v i ^ ν i : Rˣ) : R) := by
  obtain ⟨T, D, ι, k, φ, hRT, hroot, hk, hD, hsep⟩ := exists_separating_specializations R
  exact exists_forall_prime_ne_pow_of_separating (IsFractionRing.injective R (FractionRing R)) v hv
    T hRT hroot k hk D hD φ hsep

end BlockCountsUnitEquation

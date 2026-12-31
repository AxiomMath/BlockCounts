/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Specialization.BasicPowersTorsion
public import BlockCountsUnitEquation.Specialization.BasicPowersLattice
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Independence modulo `ℓ`-th powers from a separating family of specializations

Let `T` be a subring of a field `L` containing the image of a domain `R` and closed under `ℓ`-th
roots, and let `φᵢ : T → kᵢ` be ring maps to number fields `kᵢ ⊆ ℂ` of bounded degree that
jointly separate points of `T`. Then units `v₁, …, v_b` of `R` independent modulo torsion stay
independent modulo `ℓ`-th powers of `L` for all large primes `ℓ`: finitely many `φᵢ` are
jointly injective modulo torsion on `⟨v⟩` (roots of unity in the `kᵢ` have bounded order), and
the images of an `ℓ`-th root of `v ^ ν` under them have heights bounded independently of `ℓ`
(Northcott).
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Height

/-- If `ℓ ≠ ℓ'` are primes, `ν < ℓ` pointwise and `ℓ' • ν = ℓ • ν'`, then `ν = 0`. -/
theorem eq_zero_of_smul_sub_smul_eq_zero {b ℓ ℓ' : ℕ} (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime)
    (hne : ℓ ≠ ℓ') {ν ν' : Fin b → ℕ} (hν : ∀ i, ν i < ℓ)
    (h : (ℓ' : ℤ) • (fun j => (ν j : ℤ)) - (ℓ : ℤ) • (fun j => (ν' j : ℤ)) = 0) : ν = 0 := by
  funext i
  have hi : (ℓ' : ℤ) * ν i = ℓ * ν' i := by
    have := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  exact Nat.eq_zero_of_dvd_of_lt
    (((Nat.coprime_primes hℓ hℓ').mpr hne).dvd_of_dvd_mul_left ⟨ν' i, by exact_mod_cast hi⟩) (hν i)

/-- An `ℓ`-th root of `∏ wⱼ ^ νⱼ` with `νⱼ < ℓ` has height at most `∑ h(wⱼ)`. -/
theorem logHeight₁_le_sum_of_pow_eq_prod {K : Type*} [Field K] [AdmissibleAbsValues K]
    {b ℓ : ℕ} (hℓ : 0 < ℓ) (w : Fin b → K) (ν : Fin b → ℕ) (hν : ∀ j, ν j < ℓ) {u : K}
    (hu : u ^ ℓ = ∏ j, w j ^ ν j) : logHeight₁ u ≤ ∑ j, logHeight₁ (w j) := by
  have h1 : (ℓ : ℝ) * logHeight₁ u ≤ ℓ * ∑ j, logHeight₁ (w j) := by
    rw [← logHeight₁_pow, hu]
    refine (logHeight₁_prod_le _ _).trans ?_
    simp only [logHeight₁_pow, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hν j).le) (zero_le_logHeight₁ _)
  exact le_of_mul_le_mul_left h1 (by exact_mod_cast hℓ)

/-- If a family of ring maps to number fields of degree at most `D` separates the points of `T`,
and every image of `x` is a root of unity, then `x ^ (2 * D)! = 1`. -/
theorem pow_factorial_eq_one_of_separating {T : Type*} [CommRing T] {ι : Type*}
    (k : ι → IntermediateField ℚ ℂ) (hk : ∀ i, FiniteDimensional ℚ (k i)) (D : ℕ)
    (hD : ∀ i, Module.finrank ℚ (k i) ≤ D) (φ : ∀ i, T →+* k i)
    (hsep : ∀ x : T, (∀ i, φ i x = 0) → x = 0) {x : T}
    (hx : ∀ i, ∃ M, 0 < M ∧ φ i x ^ M = 1) : x ^ (2 * D).factorial = 1 := by
  rw [← sub_eq_zero]
  refine hsep _ fun i => ?_
  obtain ⟨M, hM, h⟩ := hx i
  have := hk i
  simp [pow_factorial_eq_one_of_pow_eq_one (hD i) hM h]

/-- Finitely many of a separating family of specializations to number fields of bounded degree
detect the relations `ℓ' • ν = ℓ • ν'` among powers of units independent modulo torsion. -/
theorem exists_finset_smul_sub_smul_eq_zero_of_separating {R T : Type*} [CommRing R]
    [CommRing T] {ρ : R →+* T} (hρ : Function.Injective ρ) {b : ℕ} (v : Fin b → Rˣ)
    (hv : ∀ n : Fin b → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ i, v i ^ n i) ^ m = 1) → n = 0)
    {ι : Type*} (k : ι → IntermediateField ℚ ℂ) (hk : ∀ i, FiniteDimensional ℚ (k i))
    (D : ℕ) (hD : ∀ i, Module.finrank ℚ (k i) ≤ D) (φ : ∀ i, T →+* k i)
    (hsep : ∀ x : T, (∀ i, φ i x = 0) → x = 0) :
    ∃ s : Finset ι, ∀ (ℓ ℓ' : ℕ) (ν ν' : Fin b → ℕ),
      (∀ i ∈ s, φ i (ρ ((∏ j, v j ^ ν j : Rˣ) : R)) ^ ℓ' =
        φ i (ρ ((∏ j, v j ^ ν' j : Rˣ) : R)) ^ ℓ) →
      (ℓ' : ℤ) • (fun j => (ν j : ℤ)) - (ℓ : ℤ) • (fun j => (ν' j : ℤ)) = 0 := by
  classical
  let e : (Fin b → ℤ) → Rˣ := fun n => ∏ i, v i ^ n i
  let E : ∀ i, (Fin b → ℤ) → (k i)ˣ := fun i n =>
    Units.map (φ i).toMonoidHom (Units.map ρ.toMonoidHom (e n))
  have hEadd : ∀ i x y, E i (x + y) = E i x * E i y := fun i x y => by
    simp [E, e, zpow_add, Finset.prod_mul_distrib]
  have hEneg : ∀ i x, E i (-x) = (E i x)⁻¹ := fun i x => by
    simp [E, e, zpow_neg, Finset.prod_inv_distrib]
  have hEsmul : ∀ i (a : ℤ) x, E i (a • x) = (E i x) ^ a := fun i a x => by
    simp [E, e, zpow_mul', Finset.prod_zpow]
  have hEnat : ∀ i (ν : Fin b → ℕ), ((E i (fun j => (ν j : ℤ)) : (k i)ˣ) : k i) =
      φ i (ρ ((∏ j, v j ^ ν j : Rˣ) : R)) := fun i ν => by
    simp [E, e]
  let P : ι → (Fin b → ℤ) → Prop := fun i n => IsOfFinOrder (E i n)
  have hall : ∀ n, (∀ i, P i n) → n = 0 := by
    intro n hn
    refine hv n ⟨(2 * D).factorial, Nat.factorial_pos _, Units.ext ?_⟩
    have hT : ρ ((e n : R) ^ (2 * D).factorial) = ρ 1 := by
      rw [map_pow, map_one]
      refine pow_factorial_eq_one_of_separating k hk D hD φ hsep fun i => ?_
      obtain ⟨M, hM, hEM⟩ := isOfFinOrder_iff_pow_eq_one.mp (hn i)
      exact ⟨M, hM, by simpa [E] using congrArg (fun u : (k i)ˣ => (u : k i)) hEM⟩
    simpa [e] using hρ hT
  obtain ⟨s, hs⟩ := exists_finset_forall_eq_zero_of_saturated P
    (fun i => by simp [P, E, e])
    (fun i x y hx hy => by simpa only [P, hEadd] using hx.mul hy)
    (fun i x hx => by simpa only [P, hEneg] using hx.inv)
    (fun i a x ha hx => by
      simp only [P, hEsmul] at hx ⊢
      rcases Int.natAbs_eq a with h | h
      · rw [h, zpow_natCast] at hx
        exact hx.of_pow (by omega)
      · rw [h, zpow_neg, zpow_natCast] at hx
        exact hx.of_inv.of_pow (by omega))
    hall
  refine ⟨s, fun ℓ ℓ' ν ν' h => hs _ fun i hi => ?_⟩
  have hE : E i ((ℓ' : ℤ) • (fun j => (ν j : ℤ)) - (ℓ : ℤ) • (fun j => (ν' j : ℤ))) = 1 := by
    simp only [sub_eq_add_neg, hEadd, hEneg, hEsmul]
    rw [mul_inv_eq_one]
    apply Units.ext
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, hEnat]
    exact h i hi
  simp only [P, hE]
  exact IsOfFinOrder.one

/-- Given a subring `T ⊇ R` of `L` closed under roots and a family of ring maps from `T` to number
fields of bounded degree that separates the points of `T`, only finitely many primes `ℓ` admit a
nonzero `ν < ℓ` with `∏ vᵢ ^ νᵢ` an `ℓ`-th power in `L`. -/
theorem finite_setOf_prime_exists_pow_eq_of_separating {R : Type*} [CommRing R] {L : Type*}
    [Field L] [Algebra R L] (hinj : Function.Injective (algebraMap R L)) {b : ℕ} (v : Fin b → Rˣ)
    (hv : ∀ n : Fin b → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ i, v i ^ n i) ^ m = 1) → n = 0)
    (T : Subring L) (hRT : ∀ r, algebraMap R L r ∈ T)
    (hroot : ∀ (y : L) (ℓ : ℕ), 0 < ℓ → y ^ ℓ ∈ T → y ∈ T)
    {ι : Type*} (k : ι → IntermediateField ℚ ℂ) (hk : ∀ i, FiniteDimensional ℚ (k i))
    (D : ℕ) (hD : ∀ i, Module.finrank ℚ (k i) ≤ D) (φ : ∀ i, T →+* k i)
    (hsep : ∀ x : T, (∀ i, φ i x = 0) → x = 0) :
    {ℓ : ℕ | ℓ.Prime ∧ ∃ ν : Fin b → ℕ, (∀ i, ν i < ℓ) ∧ ν ≠ 0 ∧
      ∃ y : L, y ^ ℓ = algebraMap R L ((∏ i, v i ^ ν i : Rˣ) : R)}.Finite := by
  classical
  let ρ : R →+* T := (algebraMap R L).codRestrict T hRT
  have hρ : Function.Injective ρ := fun x y h => hinj (congrArg Subtype.val h)
  obtain ⟨s, hs⟩ := exists_finset_smul_sub_smul_eq_zero_of_separating hρ v hv k hk D hD φ hsep
  have hpowT : ∀ (ℓ : ℕ) (w : R) (y : L) (hy : y ∈ T), y ^ ℓ = algebraMap R L w →
      (⟨y, hy⟩ : T) ^ ℓ = ρ w := by
    intro ℓ w y hy h
    apply Subtype.ext
    simpa [ρ] using h
  have hnf : ∀ i, NumberField (k i) := fun i => { to_finiteDimensional := hk i }
  let C : ι → ℝ := fun i => ∑ j, logHeight₁ (φ i (ρ (v j : R)))
  let G : (s → ℂ) → Set ℕ := fun c => {ℓ | ℓ.Prime ∧ ∃ ν : Fin b → ℕ, (∀ i, ν i < ℓ) ∧
    ν ≠ 0 ∧ ∃ (y : L) (hy : y ∈ T), y ^ ℓ = algebraMap R L ((∏ i, v i ^ ν i : Rˣ) : R) ∧
      ∀ j : s, ((φ j ⟨y, hy⟩ : k j) : ℂ) = c j}
  let Cset : Set (s → ℂ) :=
    Set.pi Set.univ fun j : s => ((↑) : k j → ℂ) '' {x | logHeight₁ x ≤ C j}
  have hCset : Cset.Finite :=
    Set.Finite.pi fun j => (NumberField.finite_setOfPred_logHeight₁_le (k j) _).image _
  refine (hCset.biUnion fun c _ => (?_ : (G c).Subsingleton).finite).subset ?_
  · rintro ℓ ⟨hℓ, ν, hν, hν0, y, hyT, hy, hc⟩ ℓ' ⟨hℓ', ν', hν', hν0', y', hyT', hy', hc'⟩
    by_contra hne
    refine hν0 (eq_zero_of_smul_sub_smul_eq_zero hℓ hℓ' hne hν (hs ℓ ℓ' ν ν' fun j hj => ?_))
    have hu : φ j ⟨y, hyT⟩ = φ j ⟨y', hyT'⟩ :=
      Subtype.ext ((hc ⟨j, hj⟩).trans (hc' ⟨j, hj⟩).symm)
    rw [← hpowT ℓ _ y hyT hy, ← hpowT ℓ' _ y' hyT' hy', map_pow, map_pow, hu, ← pow_mul,
      ← pow_mul, mul_comm]
  · rintro ℓ ⟨hℓ, ν, hν, hν0, y, hy⟩
    have hy' := hroot y ℓ hℓ.pos (hy ▸ hRT _)
    refine Set.mem_iUnion₂.mpr ⟨fun j => ((φ j ⟨y, hy'⟩ : k j) : ℂ), ?_,
      ⟨hℓ, ν, hν, hν0, y, hy', hy, fun j => rfl⟩⟩
    intro j _
    refine ⟨φ j ⟨y, hy'⟩, logHeight₁_le_sum_of_pow_eq_prod hℓ.pos
      (fun i => φ j (ρ (v i : R))) ν hν ?_, rfl⟩
    rw [← map_pow, hpowT ℓ _ y hy' hy]
    simp

/-- Units of `R` independent modulo torsion stay independent modulo `ℓ`-th powers of `L` for all
large primes `ℓ`, given a subring `T ⊇ R` of `L` closed under `ℓ`-th roots and a family of ring
maps from `T` to number fields of bounded degree that separates the points of `T`. -/
theorem exists_forall_prime_ne_pow_of_separating {R : Type*} [CommRing R] {L : Type*} [Field L]
    [Algebra R L] (hinj : Function.Injective (algebraMap R L)) {b : ℕ} (v : Fin b → Rˣ)
    (hv : ∀ n : Fin b → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ i, v i ^ n i) ^ m = 1) → n = 0)
    (T : Subring L) (hRT : ∀ r, algebraMap R L r ∈ T)
    (hroot : ∀ (y : L) (ℓ : ℕ), 0 < ℓ → y ^ ℓ ∈ T → y ∈ T)
    {ι : Type*} (k : ι → IntermediateField ℚ ℂ) (hk : ∀ i, FiniteDimensional ℚ (k i))
    (D : ℕ) (hD : ∀ i, Module.finrank ℚ (k i) ≤ D) (φ : ∀ i, T →+* k i)
    (hsep : ∀ x : T, (∀ i, φ i x = 0) → x = 0) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ₀ ≤ ℓ → ∀ ν : Fin b → ℕ, (∀ i, ν i < ℓ) → ν ≠ 0 →
      ∀ y : L, y ^ ℓ ≠ algebraMap R L ((∏ i, v i ^ ν i : Rˣ) : R) := by
  obtain ⟨M, hM⟩ :=
    (finite_setOf_prime_exists_pow_eq_of_separating hinj v hv T hRT hroot k hk D hD φ hsep).bddAbove
  refine ⟨M + 1, fun ℓ hℓ hle ν hν hν0 y hy => ?_⟩
  have := hM ⟨hℓ, ν, hν, hν0, y, hy⟩
  omega

end BlockCountsUnitEquation

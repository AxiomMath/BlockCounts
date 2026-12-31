/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Reduction.RelationLattice
public import BlockCountsUnitEquation.Defs.Reduction
public import BlockCountsUnitEquation.ReducedNorm.DetExpansion

/-!
# The minimal relation extracted from an expanded determinant

Suppose that in a field `k`
`1 + ∑_{j < d} ∑_I c_{j I} ∏_ν ∏_{i ∈ I_ν} y_{ν i} − u = 0`, where `I` runs over the maps
`Fin B → {(j + 1)-subsets of Fin d}`. The smallest vanishing subsum containing the constant `1` is
a minimal vanishing sum of at most `2 + d binom(d, ⌊d/2⌋) ^ B` terms `c' z`, with `z₀ = 1`, every
`z` a product of distinct variables among the `d B + 1` values `y_{ν i}` and `u`, every
coefficient `1`, `−1` or some `c_{j I}`, and at least one `z` equal to `u` or to a monomial
`∏_ν ∏_{i ∈ I_ν} y_{ν i}`.

## Main results

* `exists_minimalRelation_of_add_sum_sub_eq_zero`: the minimal relation.
* `det_one_sub_mul_prod_eq_one_add_sum`: the determinant expansion with its constant term `1`
  split off.
* `exists_monoidHom_ker_eq_torsion_of_surjective`: a surjective image of a group with lattice
  coordinates modulo torsion has lattice coordinates modulo torsion (not necessarily surjective).
-/

@[expose] public section

namespace BlockCountsUnitEquation

namespace RelationOneSided

open Height Finset

/-- The sum `∑_{j < d} binom(d, j + 1) ^ B` is at most `d binom(d, ⌊d/2⌋) ^ B`. -/
theorem sum_choose_succ_pow_le (d B : ℕ) :
    ∑ j : Fin d, d.choose (j + 1) ^ B ≤ d * d.choose (d / 2) ^ B := by
  have : ∑ j : Fin d, d.choose (j + 1) ^ B ≤ ∑ _j : Fin d, d.choose (d / 2) ^ B :=
    Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left (Nat.choose_le_middle _ _) _
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using this

/-- **The minimal relation of an expansion.** From
`1 + ∑_{j, I} c_{j I} ∏_ν ∏_{i ∈ I_ν} y_{ν i} − u = 0`, the smallest vanishing subsum containing
`1` gives a minimal vanishing sum `∑ c'_i z_i` with `z_0 = 1`, `z_i` products of distinct
variables `y'`, which are the `y_{ν i}` and `u`, and coefficients `1`, `−1` or `c_{j I}`. -/
theorem exists_minimalRelation_of_add_sum_sub_eq_zero {k : Type*} [Field k] {d B : ℕ}
    (y : Fin B → Fin d → k) (u : k)
    (c : (j : Fin d) → (Fin B → {s : Finset (Fin d) // s.card = j + 1}) → k)
    (h : 1 + ∑ j, ∑ I, c j I * ∏ ν, ∏ i ∈ (I ν).1, y ν i - u = 0) :
    ∃ (m : ℕ) (c' z : Fin (m + 1) → k) (y' : Fin (d * B + 1) → k)
      (e : Fin (m + 1) → Fin (d * B + 1) → ℕ),
      IsMinimalVanishingSum (fun i ↦ c' i * z i) ∧ z 0 = 1 ∧
      (∀ i, z i = ∏ ν, y' ν ^ e i ν) ∧ (∀ i ν, e i ν ≤ 1) ∧
      (∀ ν, y' ν = u ∨ ∃ ν' i, y' ν = y ν' i) ∧
      m + 1 ≤ 2 + d * d.choose (d / 2) ^ B ∧
      (∀ i, c' i = 1 ∨ c' i = -1 ∨ ∃ j I, c' i = c j I) ∧
      ∃ i, z i = u ∨ ∃ (j : Fin d) (I : Fin B → {s : Finset (Fin d) // s.card = j + 1}),
        z i = ∏ ν, ∏ i ∈ (I ν).1, y ν i := by
  classical
  let J := Σ j : Fin d, (Fin B → {s : Finset (Fin d) // s.card = j + 1})
  let T := Option (Option J)
  let V := Option (Fin B × Fin d)
  let yV : V → k := fun o ↦ o.elim u fun p ↦ y p.1 p.2
  let mono : J → k := fun ji ↦ ∏ ν, ∏ i ∈ (ji.2 ν).1, y ν i
  let eV : T → V → ℕ := fun t o ↦ t.elim 0 fun t' ↦ t'.elim (o.elim 1 fun _ ↦ 0)
    fun ji ↦ o.elim 0 fun p ↦ if p.2 ∈ (ji.2 p.1).1 then 1 else 0
  let cT : T → k := fun t ↦ t.elim 1 fun t' ↦ t'.elim (-1) fun ji ↦ c ji.1 ji.2
  let zT : T → k := fun t ↦ t.elim 1 fun t' ↦ t'.elim u mono
  have heV : ∀ t o, eV t o ≤ 1 := by
    rintro (_ | _ | ji) (_ | p) <;> simp only [eV, Option.elim] <;> (try split_ifs) <;> omega
  have hzT : ∀ t, zT t = ∏ o, yV o ^ eV t o := by
    rintro (_ | _ | ji)
    · simp [zT, eV]
    · rw [Fintype.prod_option]
      simp [zT, eV, yV]
    · rw [Fintype.prod_option]
      simp only [zT, mono, eV, yV, pow_zero, one_mul, Option.elim_some,
        Option.elim_none, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      simp only [pow_ite, pow_one, pow_zero]
      rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hcT : ∀ t, cT t = 1 ∨ cT t = -1 ∨ ∃ j I, cT t = c j I := by
    rintro (_ | _ | ji)
    · simp [cT]
    · simp [cT]
    · exact Or.inr (Or.inr ⟨ji.1, ji.2, rfl⟩)
  let a : T → k := fun t ↦ cT t * zT t
  have hsum : ∑ t, a t = 0 := by
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sigma]
    simp only [a, cT, zT, mono, Option.elim_some, Option.elim_none]
    linear_combination h
  obtain ⟨s, hs0, hmin⟩ :=
    exists_minimal_vanishing_subfamily a hsum (i₀ := none) (by simp [a, cT, zT])
  have hcardT : Fintype.card T ≤ 2 + d * d.choose (d / 2) ^ B := by
    simp only [T, J, Fintype.card_option, Fintype.card_sigma, Fintype.card_fun,
      Fintype.card_finset_len, Fintype.card_fin]
    have := sum_choose_succ_pow_le d B
    omega
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (Finset.card_pos.2 ⟨_, hs0⟩).ne'
  let σ₀ : Fin (m + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hm])).symm
  let σ : Fin (m + 1) ≃ s := σ₀.trans (Equiv.swap (σ₀ 0) ⟨none, hs0⟩)
  have hσ0 : σ 0 = ⟨none, hs0⟩ := by simp [σ]
  let eY : Fin (d * B + 1) ≃ V :=
    (Fintype.equivFinOfCardEq (by simp [V, Fintype.card_option]; ring)).symm
  -- a second term of the minimal subsum
  obtain ⟨t₁, ht₁, ht₁0⟩ : ∃ t ∈ s, t ≠ none := by
    by_contra hcon
    push Not at hcon
    obtain rfl : s = {none} := Finset.eq_singleton_iff_unique_mem.2 ⟨hs0, hcon⟩
    simpa [a, cT, zT] using hmin.2.1
  refine ⟨m, fun i ↦ cT (σ i), fun i ↦ zT (σ i), fun ν ↦ yV (eY ν),
    fun i ν ↦ eV (σ i) (eY ν), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact minimalVanishing_comp_equiv (fun i : s ↦ a i) σ hmin
  · simp [hσ0, zT]
  · intro i
    change zT _ = _
    rw [hzT]
    exact (Equiv.prod_comp eY fun o ↦ yV o ^ eV (σ i) o).symm
  · exact fun i ν ↦ heV _ _
  · intro ν
    change yV _ = u ∨ ∃ ν' i, yV _ = y ν' i
    rcases eY ν with _ | p
    · simp [yV]
    · exact Or.inr ⟨p.1, p.2, by simp [yV]⟩
  · rw [← hm]
    exact (Finset.card_le_univ s).trans hcardT
  · exact fun i ↦ hcT _
  · refine ⟨σ.symm ⟨t₁, ht₁⟩, ?_⟩
    change zT _ = u ∨ _
    simp only [Equiv.apply_symm_apply]
    rcases t₁ with _ | _ | ji
    · exact absurd rfl ht₁0
    · exact Or.inl rfl
    · exact Or.inr ⟨ji.1, ji.2, rfl⟩

section Expansion

open Matrix

variable {E : Type*} [Field E] {d B : ℕ}

/-- The degree-`0` part of the determinant expansion is `1`. -/
theorem sum_expansionCoeff_mul_expansionMonomial_zero (C : Matrix (Fin d) (Fin d) E)
    (P : Fin B → Matrix (Fin d) (Fin d) E) (μ : Fin B → Fin d → E) (e : Fin B → ℕ) :
    ∑ I : Fin B → {s : Finset (Fin d) // s.card = 0},
      expansionCoeff 0 C P I * expansionMonomial 0 μ e I = 1 := by
  have hI : ∀ I : Fin B → {s : Finset (Fin d) // s.card = 0}, ∀ ν, (I ν).1 = ∅ :=
    fun I ν ↦ Finset.card_eq_zero.1 (I ν).2
  have hterm : ∀ I : Fin B → {s : Finset (Fin d) // s.card = 0},
      expansionCoeff 0 C P I * expansionMonomial 0 μ e I = 1 := by
    intro I
    simp [expansionCoeff, expansionMonomial, exteriorMatrix, hI, Matrix.det_isEmpty]
  rw [Finset.sum_congr rfl fun I _ ↦ hterm I, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_finset_len, Nat.choose_zero_right, one_pow, one_smul]

/-- **The determinant expansion**, with its constant term `1` split off:
`det (1 − C ∏_ν (P_ν diag(μ_ν) P_ν⁻¹) ^ {e_ν}) = 1 + ∑_{j < d} ∑_I c_I x_I`, `I` running over the
maps to `(j + 1)`-subsets. -/
theorem det_one_sub_mul_prod_eq_one_add_sum (hB : 0 < B) (C : Matrix (Fin d) (Fin d) E)
    (P : Fin B → Matrix (Fin d) (Fin d) E) (hP : ∀ ν, IsUnit (P ν).det)
    (μ : Fin B → Fin d → E) (e : Fin B → ℕ) :
    (1 - C * (List.ofFn fun ν ↦ (P ν * diagonal (μ ν) * (P ν)⁻¹) ^ e ν).prod).det =
      1 + ∑ j : Fin d, ∑ I : Fin B → {s : Finset (Fin d) // s.card = j + 1},
        expansionCoeff (j + 1) C P I * expansionMonomial (j + 1) μ e I := by
  rw [det_one_sub_mul_prod_eq_sum hB C P hP μ e, Finset.sum_range_succ',
    sum_expansionCoeff_mul_expansionMonomial_zero, add_comm,
    Finset.sum_range (fun j ↦ ∑ I : Fin B → {s : Finset (Fin d) // s.card = j + 1},
      expansionCoeff (j + 1) C P I * expansionMonomial (j + 1) μ e I)]

end Expansion

/-- If `x ≤ C (1 + y)` and `y ≤ α (h + H)` with all constants nonnegative, then
`x + y ≤ (C + (1 + C) α (1 + H)) (1 + h)`. -/
theorem add_le_mul_one_add_of_le {x y C α h H : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (hh : 0 ≤ h)
    (hH : 0 ≤ H) (hx : x ≤ C * (1 + y)) (hy : y ≤ α * (h + H)) :
    x + y ≤ (C + (1 + C) * α * (1 + H)) * (1 + h) := by
  have h1 : (1 + C) * y ≤ (1 + C) * (α * (h + H)) := mul_le_mul_of_nonneg_left hy (by linarith)
  have h2 : 0 ≤ (1 + C) * α * (H * h) := by positivity
  have h3 : 0 ≤ C * h := mul_nonneg hC hh
  nlinarith

/-- The quotient of a commutative group by its torsion subgroup is torsion-free. -/
theorem torsion_quotient_torsion_eq_bot (G : Type*) [CommGroup G] :
    CommGroup.torsion (G ⧸ CommGroup.torsion G) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H x =>
    rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hx
    obtain ⟨n, hn, hxn⟩ := hx
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, CommGroup.mem_torsion,
      isOfFinOrder_iff_pow_eq_one] at hxn
    obtain ⟨m, hm, hxm⟩ := hxn
    rw [QuotientGroup.eq_one_iff, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨n * m, Nat.mul_pos hn hm, by rw [pow_mul, hxm]⟩

/-- If `Λ` has lattice coordinates modulo torsion, so does every quotient `Γ` of `Λ`: there is a
homomorphism `Γ →* ℤ^{b'}` with kernel the torsion of `Γ`. -/
theorem exists_monoidHom_ker_eq_torsion_of_surjective {Λ Γ : Type*} [CommGroup Λ] [CommGroup Γ]
    {b : ℕ} (φ : Λ →* Multiplicative (Fin b → ℤ)) (hker : φ.ker = CommGroup.torsion Λ)
    (hsurj : Function.Surjective φ) (ψ : Λ →* Γ) (hψ : Function.Surjective ψ) :
    ∃ (b' : ℕ) (χ : Γ →* Multiplicative (Fin b' → ℤ)), χ.ker = CommGroup.torsion Γ := by
  let π : Λ →* Γ ⧸ CommGroup.torsion Γ := (QuotientGroup.mk' (CommGroup.torsion Γ)).comp ψ
  have hπ : Function.Surjective π := (QuotientGroup.mk'_surjective _).comp hψ
  have hle : φ.ker ≤ π.ker := by
    intro x hx
    rw [hker, CommGroup.mem_torsion] at hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, CommGroup.mem_torsion]
    rw [isOfFinOrder_iff_pow_eq_one] at hx ⊢
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, hn, by rw [← map_pow, hxn, map_one]⟩
  let θ : Multiplicative (Fin b → ℤ) →* Γ ⧸ CommGroup.torsion Γ :=
    (QuotientGroup.lift φ.ker π hle).comp
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).symm.toMonoidHom
  have hθ : Function.Surjective θ := by
    intro y
    obtain ⟨x, rfl⟩ := hπ y
    refine ⟨φ x, ?_⟩
    have : (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).symm (φ x) = (x : Λ ⧸ φ.ker) :=
      (MulEquiv.symm_apply_eq _).2 rfl
    simp only [θ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this]
    rfl
  have : Group.FG (Γ ⧸ CommGroup.torsion Γ) := Group.fg_of_surjective hθ
  obtain ⟨b', φ', hker', -⟩ := exists_latticeCoordinates (Γ ⧸ CommGroup.torsion Γ)
  refine ⟨b', φ'.comp (QuotientGroup.mk' _), ?_⟩
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hker',
    torsion_quotient_torsion_eq_bot, Subgroup.mem_bot, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]

end RelationOneSided

end BlockCountsUnitEquation

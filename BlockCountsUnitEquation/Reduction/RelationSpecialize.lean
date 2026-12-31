/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Reduction.RelationLattice
public import BlockCountsUnitEquation.Defs.Specialization

/-!
# The specialization used in Proposition 3.2

Given height-comparing specializations for `K`, a finite extension `E` of `K`, a finite set `X` of
nonzero elements and a finite set `Y` of elements of `E`, there are a finitely generated
`ℚ`-subalgebra `R ∋ X, X⁻¹, Y`, a finitely generated `Λ ≤ Rˣ` containing `X`, a ring map `τ` from
`R` to a number field `k`, lattice coordinates `φ` on `Λ` comparing `h ∘ τ` with `‖φ ·‖₁`, and a
finite set `S` of places at which `τ Λ` consists of `S`-units.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open NumberField Height

/-- The supremum of the values of an absolute value on a tuple with an entry `1` is at least
`1`. -/
theorem one_le_iSup_of_eq_one {k : Type*} [Field k] {ι : Type*} [Finite ι]
    (v : AbsoluteValue k ℝ) (z : ι → k) {i₀ : ι} (h0 : z i₀ = 1) :
    1 ≤ ⨆ j, v (z j) := by
  calc (1:ℝ) = v (z i₀) := by rw [h0, map_one]
    _ ≤ ⨆ j, v (z j) := le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩

/-- The supremum of the nonarchimedean absolute values of a tuple with an entry `1` has finite
multiplicative support. -/
theorem hasFiniteMulSupport_iSup_of_eq_one {k : Type*} [Field k] [AdmissibleAbsValues k]
    {ι : Type*} [Finite ι] (z : ι → k) {i₀ : ι} (h0 : z i₀ = 1) :
    Function.HasFiniteMulSupport
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal => ⨆ j, v.1 (z j)) := by
  unfold Function.HasFiniteMulSupport
  apply Set.Finite.subset
    (s := ⋃ j ∈ {j : ι | z j ≠ 0},
      Function.mulSupport (fun v : Height.AdmissibleAbsValues.nonarchAbsVal => v.1 (z j)))
  · exact (Set.toFinite _).biUnion fun j hj => Height.AdmissibleAbsValues.hasFiniteMulSupport hj
  · intro v hv
    simp only [Function.mem_mulSupport] at hv ⊢
    rw [Set.mem_iUnion₂]
    by_contra hcon
    rw [not_exists] at hcon
    refine hv (le_antisymm (Real.iSup_le (fun j => ?_) zero_le_one)
      (one_le_iSup_of_eq_one v.1 z h0))
    by_cases hzj : z j = 0
    · simp [hzj]
    · exact le_of_not_gt fun hgt => hcon j ⟨hzj, hgt.ne'⟩

/-- The function `v ↦ max (v x) 1` on nonarchimedean absolute values has finite multiplicative
support. -/
theorem hasFiniteMulSupport_max_one {k : Type*} [Field k] [AdmissibleAbsValues k] (x : k) :
    Function.HasFiniteMulSupport
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal => max (v.1 x) 1) := by
  unfold Function.HasFiniteMulSupport
  by_cases hx : x = 0
  · exact Set.finite_empty.subset fun v hv => by simp [hx] at hv
  · refine (Height.AdmissibleAbsValues.hasFiniteMulSupport hx).subset fun v hv => ?_
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun hc => hv (max_eq_right hc.le)

/-- The height of a tuple with an entry `1` dominates the height of each entry. -/
theorem logHeight₁_le_logHeight_of_eq_one {k : Type*} [Field k] [AdmissibleAbsValues k]
    {ι : Type*} [Finite ι] (z : ι → k) {i₀ : ι} (h0 : z i₀ = 1) (i : ι) :
    logHeight₁ (z i) ≤ logHeight z := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h0
  have hle : mulHeight₁ (z i) ≤ mulHeight z := by
    unfold mulHeight mulHeight₁
    simp only [hz, ↓reduceIte]
    apply mul_le_mul
    · apply Multiset.prod_map_le_prod_map₀
      · exact fun v _ => zero_le_one.trans (le_max_right _ _)
      · exact fun v _ =>
          max_le (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩)
            (one_le_iSup_of_eq_one v z h0)
    · exact finprod_le_finprod₀ (hasFiniteMulSupport_max_one (z i))
        (fun v => zero_le_one.trans (le_max_right _ _)) (hasFiniteMulSupport_iSup_of_eq_one z h0)
        fun v => max_le (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩)
          (one_le_iSup_of_eq_one v.1 z h0)
    · exact finprod_nonneg fun v => zero_le_one.trans (le_max_right _ _)
    · refine Multiset.prod_nonneg fun x hx => ?_
      obtain ⟨w, _, rfl⟩ := Multiset.mem_map.1 hx
      exact Real.iSup_nonneg fun _ => w.nonneg _
  unfold logHeight₁ logHeight
  exact Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight₁ (z i))) hle

/-- If `K` has height-comparing specializations, `E` is a finite extension of `K`, and `X`, `Y` are
finite subsets of `E` with `0 ∉ X`, then there are a `ℚ`-subalgebra `R` of `E` containing `Y`, a
subgroup `Λ` of `Rˣ` whose elements include every `x ∈ X`, a ring map `τ : R →+* k` to a number
field `k`, a surjective homomorphism `φ : Λ → ℤᵇ` whose kernel is the torsion of `Λ`, a constant
`C > 0` with `logHeight₁ (τ x)` and `‖φ x‖₁` bounded by `C` times each other on `Λ`, and a finite
set `S` of finite places of `k` such that `τ x` is an `S`-unit for every `x ∈ Λ`. -/
theorem exists_relationSpecialization {K : Type} [Field K] (hK : HasHeightSpecializations K)
    (E : Type) [Field E] [CharZero E] [Algebra K E] [FiniteDimensional K E]
    (X Y : Finset E) (hX : (0 : E) ∉ X) :
    ∃ (R : Subalgebra ℚ E) (k : Type) (_ : Field k) (_ : NumberField k) (τ : R →+* k)
      (Λ : Subgroup Rˣ) (b : ℕ) (φ : Λ →* Multiplicative (Fin b → ℤ)) (C : ℝ)
      (S : Finset (FinitePlace k)),
      (∀ y ∈ Y, y ∈ R) ∧ (∀ x ∈ X, ∃ u ∈ Λ, ((u : Rˣ) : E) = x) ∧
      φ.ker = CommGroup.torsion Λ ∧ Function.Surjective φ ∧ 0 < C ∧
      (∀ x : Λ,
        logHeight₁ (τ ((x : Rˣ) : R)) ≤ C * ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| ∧
        ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| ≤ C * logHeight₁ (τ ((x : Rˣ) : R))) ∧
      (∀ x : Λ, IsSUnit S (τ ((x : Rˣ) : R))) := by
  classical
  set R : Subalgebra ℚ E := Algebra.adjoin ℚ (↑(X ∪ X.image (·⁻¹) ∪ Y) : Set E)
  have hRfg : R.FG := Subalgebra.fg_adjoin_finset _
  have memX : ∀ x ∈ X, x ∈ R := fun x hx => Algebra.subset_adjoin (by simp [hx])
  have memXinv : ∀ x ∈ X, x⁻¹ ∈ R := fun x hx =>
    Algebra.subset_adjoin (by simp only [Finset.coe_union, Finset.coe_image, Set.mem_union,
      Set.mem_image, Finset.mem_coe]; exact Or.inl (Or.inr ⟨x, hx, rfl⟩))
  have memY : ∀ y ∈ Y, y ∈ R := fun y hy => Algebra.subset_adjoin (by simp [hy])
  have hne : ∀ x ∈ X, x ≠ 0 := fun x hx h => hX (h ▸ hx)
  let u : X → Rˣ := fun x =>
    { val := ⟨x, memX x x.2⟩
      inv := ⟨(x : E)⁻¹, memXinv x x.2⟩
      val_inv := Subtype.ext (by simp [hne x x.2])
      inv_val := Subtype.ext (by simp [hne x x.2]) }
  set Λ : Subgroup Rˣ := Subgroup.closure (Set.range u)
  have hΛfg : Λ.FG := (Subgroup.fg_iff _).2 ⟨_, rfl, Set.finite_range u⟩
  obtain ⟨k, _, _, τ, hτ⟩ := hK E R hRfg Λ hΛfg
  have : Group.FG Λ := (Group.fg_iff_subgroup_fg Λ).2 hΛfg
  obtain ⟨b, φ, hker, hsurj⟩ := exists_latticeCoordinates Λ
  obtain ⟨C, hC, hcomp⟩ := hτ b φ hker
  let Γ : Subgroup kˣ := Λ.map (Units.map (τ : R →* k))
  have hΓ : Γ.FG := (Subgroup.fg_iff _).2
    ⟨_, (MonoidHom.map_closure _ _).symm, (Set.finite_range u).image _⟩
  obtain ⟨S, hS⟩ := exists_finset_finitePlace_eq_one Γ hΓ
  refine ⟨R, k, inferInstance, inferInstance, τ, Λ, b, φ, C, S, memY,
    fun x hx => ⟨u ⟨x, hx⟩, Subgroup.subset_closure ⟨⟨x, hx⟩, rfl⟩, rfl⟩, hker, hsurj, hC,
    hcomp, fun x => ⟨(Units.map (τ : R →* k) (x : Rˣ)).ne_zero,
      fun v hv => hS (Units.map (τ : R →* k) (x : Rˣ)) ⟨x, x.2, rfl⟩ v hv⟩⟩

end BlockCountsUnitEquation

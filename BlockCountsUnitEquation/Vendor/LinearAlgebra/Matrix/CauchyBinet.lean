/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Axiom Math
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.PowersetCard
public import StacksCore.LinearAlgebra.Matrix.Minor

/-!
# The Cauchy–Binet formula

For a commutative ring `R`, a matrix `A` with `n` rows and a finite linearly ordered column type
`ι`, and a matrix `B` with rows `ι` and `n` columns, the determinant of the `n × n` product is the
sum, over the `n`-element subsets `s` of `ι`, of the product of the `n × n` minors of `A` and `B`
on `s`:

`det (A * B) = ∑ s, det (A.submatrix id s) * det (B.submatrix s id)`.

The subsets are the elements of `Set.powersetCard ι n`. Each subset `s` is enumerated in
increasing order by `Set.powersetCard.ofFinEmbEquiv.symm s : Fin n ↪o ι`. The sum is empty, and
so the determinant vanishes, when `ι` has fewer than `n` elements.

The proof reindexes the rectangular Cauchy–Binet formula
`Matrix.det_mul_eq_sum_prod_mul_det_submatrix` of `StacksCore.LinearAlgebra.Matrix.Minor`. There the
sum runs over all maps `r : Fin n → ι`; a non-injective `r` contributes zero, because two rows of
`B.submatrix r id` agree, and the injective maps `r` are in bijection with the pairs `(s, σ)` of an
`n`-element subset `s` of `ι` and a permutation `σ` of `Fin n`, through
`r = Set.powersetCard.ofFinEmbEquiv.symm s ∘ σ`. The statement and the declaration names are taken
from Michel Hua's (@mycaule) closed Mathlib pull request mathlib4#44757, which proves them through
the exterior-power pairing `exteriorPower.pairingDual` instead; neither that pull request nor the
earlier closed pull requests mathlib4#40473 and mathlib4#44209 is part of Mathlib at the pinned
revision.

## Main results

* `Matrix.det_mul_eq_sum_powersetCard`: the Cauchy–Binet formula for `n × ι` and `ι × n`
  matrices.
* `Matrix.det_mul_eq_sum_powersetCard_of_equiv`: the same formula for rows indexed by any finite
  type `κ` with an enumeration `κ ≃ Fin n`.
* `Matrix.det_mul_eq_sum_card_eq`: the same formula with no order on the column type, the sum
  running over the subtype `{s : Finset κ // s.card = p}`.

## Provenance
Vendored from Axiom Math's internal Lean library (commit 2b2074d),
`Math/LinearAlgebra/Matrix/CauchyBinet.lean`.
Adapted from `CslibFrontier/Foundations/LinearAlgebra/Matrix/CauchyBinet.lean` of
https://github.com/cslib-community/cslib-frontier@2bbb3c69650955a9771343f0b1c99bb160247373
(Apache 2.0), to Mathlib and Stacks only: `Matrix.det_mul_eq_sum_powersetCard` is derived from
`Matrix.det_mul_eq_sum_prod_mul_det_submatrix` of https://github.com/AxiomMath/Stacks
(`StacksCore/LinearAlgebra/Matrix/Minor.lean`), the rectangular Cauchy–Binet formula summed over all
maps `Fin n → ι`, instead of from the exterior-power pairing.

-/

@[expose] public section

open Set.powersetCard Module

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι] {n : ℕ}

/-- **The Cauchy–Binet formula.** The determinant of the product of an `n × ι` matrix and an
`ι × n` matrix is the sum, over the `n`-element subsets `s` of `ι`, of the products of the
`n × n` minors on the columns `s` of `A` and the rows `s` of `B`. -/
theorem det_mul_eq_sum_powersetCard (A : Matrix (Fin n) ι R) (B : Matrix ι (Fin n) R) :
    (A * B).det = ∑ s : Set.powersetCard ι n,
      (A.submatrix id (ofFinEmbEquiv.symm s)).det *
        (B.submatrix (ofFinEmbEquiv.symm s) id).det := by
  classical
  rw [det_mul_eq_sum_prod_mul_det_submatrix (m := Fin n) (n := ι) (B := A) (A := B)]
  have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin n → ι => ¬ Function.Injective r),
      (∏ j, A j (r j)) * (B.submatrix r id).det = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hr
    have hrow : (B.submatrix r id) i = (B.submatrix r id) j := by
      ext k
      simp [hij]
    rw [Matrix.det_zero_of_row_eq hne hrow, mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun r : Fin n → ι => Function.Injective r)
    (f := fun r => (∏ j, A j (r j)) * (B.submatrix r id).det), hzero, add_zero]
  rw [← Finset.sum_attach
    (s := Finset.univ.filter (fun r : Fin n → ι => Function.Injective r))
    (f := fun r => (∏ j, A j (r j)) * (B.submatrix r id).det), Finset.attach_eq_univ]
  have hinj : ∀ s : Set.powersetCard ι n,
      Finset.univ.image (ofFinEmbEquiv.symm s) = (s : Finset ι) := by
    intro s
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact Finset.image_orderEmbOfFin_univ _ _
  have himg : ∀ (s : Set.powersetCard ι n) (σ : Equiv.Perm (Fin n)),
      Finset.univ.image ((ofFinEmbEquiv.symm s) ∘ σ) = (s : Finset ι) := by
    intro s σ
    rw [Finset.image_comp, Finset.image_univ_equiv σ, hinj s]
  have hbij : (∑ p : Set.powersetCard ι n × Equiv.Perm (Fin n),
      (∏ j, A j ((ofFinEmbEquiv.symm p.1) (p.2 j))) *
        (B.submatrix ((ofFinEmbEquiv.symm p.1) ∘ p.2) id).det)
      = ∑ r : {r : Fin n → ι // r ∈ Finset.univ.filter (fun r => Function.Injective r)},
        (∏ j, A j (r.1 j)) * (B.submatrix r.1 id).det := by
    let Φ : Set.powersetCard ι n × Equiv.Perm (Fin n) →
        {r : Fin n → ι // r ∈ Finset.univ.filter (fun r => Function.Injective r)} :=
      fun p => ⟨(ofFinEmbEquiv.symm p.1) ∘ p.2,
        Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (ofFinEmbEquiv.symm p.1).injective.comp p.2.injective⟩⟩
    have hΦ : Function.Bijective Φ := by
      constructor
      · rintro ⟨s₁, σ₁⟩ ⟨s₂, σ₂⟩ h
        have h' : (ofFinEmbEquiv.symm s₁) ∘ σ₁ = (ofFinEmbEquiv.symm s₂) ∘ σ₂ := by
          simpa [Φ] using congrArg Subtype.val h
        have hs : s₁ = s₂ := by
          refine Subtype.ext ?_
          rw [← himg s₁ σ₁, ← himg s₂ σ₂, h']
        have hσ : σ₁ = σ₂ := by
          have h'' : (ofFinEmbEquiv.symm s₁) ∘ σ₁ = (ofFinEmbEquiv.symm s₁) ∘ σ₂ := by
            rw [h', ← hs]
          exact Equiv.ext fun j => (ofFinEmbEquiv.symm s₁).injective (congrFun h'' j)
        rw [hσ, hs]
      · intro r
        have hrinj : Function.Injective (r : Fin n → ι) := (Finset.mem_filter.1 r.2).2
        let s : Set.powersetCard ι n :=
          ⟨Finset.univ.image (r : Fin n → ι), by
            rw [Set.powersetCard.mem_iff, Finset.card_image_of_injective _ hrinj]
            simp⟩
        have hmem : ∀ j, (r : Fin n → ι) j ∈ Finset.univ.image (ofFinEmbEquiv.symm s) := by
          intro j
          rw [hinj s]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        choose σf hσf using fun j => Finset.mem_image.1 (hmem j)
        have hσf' : ∀ j, (ofFinEmbEquiv.symm s) (σf j) = (r : Fin n → ι) j :=
          fun j => (hσf j).2
        have hσinj : Function.Injective σf := fun i j hij =>
          hrinj (by rw [← hσf' i, ← hσf' j, hij])
        let σ : Equiv.Perm (Fin n) :=
          Equiv.ofBijective σf ⟨hσinj, Finite.injective_iff_surjective.1 hσinj⟩
        refine ⟨(s, σ), ?_⟩
        refine Subtype.ext (funext fun j => ?_)
        exact hσf' j
    refine Fintype.sum_bijective Φ hΦ _ _ fun p => ?_
    rfl
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  set e : Fin n ↪o ι := ofFinEmbEquiv.symm s with he
  have hdet : ∀ σ : Equiv.Perm (Fin n), (B.submatrix (e ∘ σ) id).det =
      ((Equiv.Perm.sign σ : ℤ) : R) * (B.submatrix e id).det := by
    intro σ
    have hsub : B.submatrix (e ∘ σ) id = (B.submatrix e id).submatrix σ id := by
      ext i j
      simp
    rw [hsub, Matrix.det_permute]
  have hleib : (A.submatrix id e).det = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ j, A j (e (σ j)) := by
    rw [Matrix.det_apply']
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
    simp only [Equiv.inv_apply, Matrix.submatrix_apply, id]
    rw [Equiv.Perm.sign_inv]
    congr 1
    rw [← Equiv.prod_comp σ (fun k => A k (e (σ⁻¹ k)))]
    simp
  rw [hleib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hdet]
  ring

/-- **The Cauchy–Binet formula** for square products indexed by a finite type `κ` enumerated by
`e : κ ≃ Fin n`. The `n`-element subsets `s` of `ι` are enumerated as functions `κ → ι` by
composing `e` with the increasing enumeration of `s`. -/
theorem det_mul_eq_sum_powersetCard_of_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ Fin n) (A : Matrix κ ι R) (B : Matrix ι κ R) :
    (A * B).det = ∑ s : Set.powersetCard ι n,
      (A.submatrix id (ofFinEmbEquiv.symm s ∘ e)).det *
        (B.submatrix (ofFinEmbEquiv.symm s ∘ e) id).det := by
  have h := det_mul_eq_sum_powersetCard (A.submatrix e.symm id) (B.submatrix id e.symm)
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, det_submatrix_equiv_self] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← det_submatrix_equiv_self e.symm, ← det_submatrix_equiv_self e.symm
    (B.submatrix (ofFinEmbEquiv.symm s ∘ e) id)]
  simp [submatrix_submatrix, Function.comp_def]

section Unordered

variable {R κ : Type*} [CommRing R] [Fintype κ] {p : ℕ}

/-- **The Cauchy–Binet formula**, with no order on the column type. The `p`-element subsets `S` of
`κ` are enumerated by the bijection `Finset.equivFinOfCardEq` between `S` and `Fin p`; the
summand does not depend on that choice, since a reordering changes both minors by the same sign. -/
theorem det_mul_eq_sum_card_eq (A : Matrix (Fin p) κ R) (B : Matrix κ (Fin p) R) :
    (A * B).det = ∑ S : {s : Finset κ // s.card = p},
      (A.submatrix id (fun i => ((S.1.equivFinOfCardEq S.2).symm i : κ))).det *
        (B.submatrix (fun i => ((S.1.equivFinOfCardEq S.2).symm i : κ)) id).det := by
  classical
  set c : {s : Finset κ // s.card = p} → Fin p → κ :=
    fun S i => ((S.1.equivFinOfCardEq S.2).symm i : κ) with hc
  have c_inj : ∀ S, Function.Injective (c S) := fun S i j h =>
    (S.1.equivFinOfCardEq S.2).symm.injective (Subtype.ext h)
  have c_mem : ∀ S i, c S i ∈ S.1 := fun S i => ((S.1.equivFinOfCardEq S.2).symm i).2
  have c_surj : ∀ S {k : κ}, k ∈ S.1 → ∃ i, c S i = k := fun S k hk =>
    ⟨S.1.equivFinOfCardEq S.2 ⟨k, hk⟩, by simp [hc]⟩
  -- the rectangular Cauchy–Binet expansion of Stacks, in the transposed form used here
  have expand : (A * B).det = ∑ φ : Fin p → κ, (A.submatrix id φ).det * ∏ i, B (φ i) i := by
    rw [← Matrix.det_transpose (A * B), Matrix.transpose_mul,
      Matrix.det_mul_eq_sum_prod_mul_det_submatrix (m := Fin p) (n := κ) (B := Bᵀ) (A := Aᵀ)]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have h1 : (Aᵀ).submatrix φ id = (A.submatrix id φ)ᵀ := by
      ext i j
      simp
    rw [h1, Matrix.det_transpose]
    have h2 : (∏ j, Bᵀ j (φ j)) = ∏ i, B (φ i) i :=
      Finset.prod_congr rfl fun j _ => by rw [Matrix.transpose_apply]
    rw [h2, mul_comm]
  rw [expand]
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun φ _ h => by
        by_contra hφ
        obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hφ
        exact h (by rw [det_zero_of_column_eq hne (fun k => by simp [hij]), zero_mul]))]
  have hpairs : ∑ S : {s : Finset κ // s.card = p},
      (A.submatrix id (c S)).det * (B.submatrix (c S) id).det =
      ∑ x : {s : Finset κ // s.card = p} × Equiv.Perm (Fin p),
        (A.submatrix id (c x.1 ∘ x.2)).det * ∏ i, B (c x.1 (x.2 i)) i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [det_apply' (B.submatrix _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have : A.submatrix id (c S ∘ π) = (A.submatrix id (c S)).submatrix id π := rfl
    rw [this, det_permute']
    simp only [submatrix_apply, id]
    ring
  rw [hpairs]
  symm
  refine Finset.sum_bij (fun x _ => c x.1 ∘ x.2) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (c_inj x.1).comp x.2.injective
  · rintro ⟨S, π⟩ _ ⟨T, π'⟩ _ hxy
    simp only at hxy
    have hST : S = T := by
      apply Subtype.ext
      ext k
      constructor
      · intro hk
        obtain ⟨i, rfl⟩ := c_surj S hk
        have := congrFun hxy (π.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        rw [this]
        exact c_mem T _
      · intro hk
        obtain ⟨i, rfl⟩ := c_surj T hk
        have := congrFun hxy (π'.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        rw [← this]
        exact c_mem S _
    subst hST
    have : π = π' := by
      ext i
      exact congrArg Fin.val (c_inj S (congrFun hxy i))
    rw [this]
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    let S : {s : Finset κ // s.card = p} :=
      ⟨Finset.univ.image φ, by rw [Finset.card_image_of_injective _ hφ]; simp⟩
    let g : Fin p → Fin p := fun i =>
      S.1.equivFinOfCardEq S.2 ⟨φ i, Finset.mem_image_of_mem φ (Finset.mem_univ i)⟩
    have hg : Function.Injective g := by
      intro i j h
      have := (S.1.equivFinOfCardEq S.2).injective h
      exact hφ (congrArg Subtype.val this)
    refine ⟨(S, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)),
      Finset.mem_univ _, ?_⟩
    funext i
    simp [hc, g, S]
  · intro x _
    rfl

end Unordered

end Matrix

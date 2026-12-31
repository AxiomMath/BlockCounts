/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Reduction.RelationWords
public import BlockCountsUnitEquation.Reduction.LengthComparison
public import BlockCountsUnitEquation.ReducedNorm.Expanding
public import BlockCountsUnitEquation.Defs.UnitSum
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Lattice coordinates and comparing lengths

A finitely generated commutative group has lattice coordinates `φ : Λ →* ℤ^b` modulo torsion; any
homomorphism to a lattice is bounded by the `ℓ¹` norm of `φ`; finitely many places support a
finitely generated group of nonzero elements of a number field. For an expanding alphabet, the
lattice norm of the product of the letter norms along a block expression is at least a fixed
multiple of its total exponent.

## Main results

* `exists_latticeCoordinates`: A finitely generated commutative group admits a surjection onto
  some `ℤ^b` whose kernel is its torsion subgroup.
* `exists_latticeNorm_hom_le`: The `ℓ¹` norm of any homomorphism to a lattice is bounded by a
  constant multiple of the `ℓ¹` norm of lattice coordinates.
* `exists_finset_finitePlace_eq_one`: The elements of a finitely generated subgroup of `kˣ` are
  units at all but finitely many finite places.
* `exists_pos_mul_le_latticeNorm`: The lattice norm of a block expression over an expanding
  alphabet is at least a fixed positive multiple of its total exponent.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Algebra.IsCentralSimple

/-- A finitely generated commutative group `Λ` admits a surjective homomorphism `φ : Λ →* ℤ^b`
for some `b` whose kernel is the torsion subgroup of `Λ`. -/
theorem exists_latticeCoordinates (Λ : Type*) [CommGroup Λ] [Group.FG Λ] :
    ∃ (b : ℕ) (φ : Λ →* Multiplicative (Fin b → ℤ)),
      φ.ker = CommGroup.torsion Λ ∧ Function.Surjective φ := by
  set A := Additive Λ with hA
  have : AddGroup.FG A := inferInstance
  set Q := A ⧸ AddCommGroup.torsion A with hQ
  have : AddGroup.FG Q := QuotientAddGroup.fg _
  have : Module.Finite ℤ Q := by infer_instance
  have : IsAddTorsionFree Q := inferInstance
  have : Module.IsTorsionFree ℤ Q := inferInstance
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let B : Module.Basis (Fin (Module.finrank ℤ Q)) ℤ Q := Module.finBasis ℤ Q
  set F : A →+ (Fin (Module.finrank ℤ Q) → ℤ) :=
    (B.equivFun : Q ≃ₗ[ℤ] (Fin (Module.finrank ℤ Q) → ℤ)).toAddMonoidHom.comp
      (QuotientAddGroup.mk' (AddCommGroup.torsion A)) with hF
  have hFsurj : Function.Surjective F := by
    intro y
    obtain ⟨q, hq⟩ := B.equivFun.surjective y
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (AddCommGroup.torsion A) q
    refine ⟨a, ?_⟩
    rw [hF, AddMonoidHom.comp_apply, ha, ← hq]
    rfl
  have hinj : Function.Injective (B.equivFun.toAddMonoidHom) := B.equivFun.injective
  have hFker : F.ker = AddCommGroup.torsion A := by
    ext a
    rw [AddMonoidHom.mem_ker, hF, AddMonoidHom.comp_apply, map_eq_zero_iff _ hinj]
    exact QuotientAddGroup.eq_zero_iff a
  refine ⟨Module.finrank ℤ Q, AddMonoidHom.toMultiplicativeRight F, ?_, ?_⟩
  · ext x
    simp only [AddMonoidHom.toMultiplicativeRight_apply_apply, MonoidHom.mem_ker,
      CommGroup.mem_torsion]
    rw [ofAdd_eq_one]
    have hiff : F (Additive.ofMul x) = 0 ↔ Additive.ofMul x ∈ AddCommGroup.torsion A := by
      rw [← AddMonoidHom.mem_ker, hFker]
    rw [hiff, AddCommGroup.mem_torsion]
    exact isOfFinAddOrder_ofMul_iff
  · intro y
    obtain ⟨a, ha⟩ := hFsurj (Multiplicative.toAdd y)
    refine ⟨Additive.toMul a, ?_⟩
    rw [AddMonoidHom.toMultiplicativeRight_apply_apply, ofMul_toMul, ha]
    rfl

/-- If `φ : Λ →* ℤ^b` has kernel the torsion subgroup of `Λ` and `φ (u j)` is the `j`-th basis
vector, then every homomorphism `χ : Λ →* ℤ^b'` is linear in the coordinates `φ x`. -/
theorem toAdd_apply_eq_sum_latticeCoord {Λ : Type*} [CommGroup Λ] {b b' : ℕ}
    (φ : Λ →* Multiplicative (Fin b → ℤ)) (hker : φ.ker = CommGroup.torsion Λ)
    (χ : Λ →* Multiplicative (Fin b' → ℤ)) {u : Fin b → Λ}
    (hu : ∀ j, φ (u j) = Multiplicative.ofAdd (Pi.single j (1 : ℤ))) (x : Λ) (i : Fin b') :
    Multiplicative.toAdd (χ x) i =
      ∑ j, Multiplicative.toAdd (χ (u j)) i * Multiplicative.toAdd (φ x) j := by
  have hφx : φ x = ∏ j, (φ (u j)) ^ (Multiplicative.toAdd (φ x) j) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    have : ∀ j, Multiplicative.toAdd ((φ (u j)) ^ (Multiplicative.toAdd (φ x) j))
        = Multiplicative.toAdd (φ x) j • (Pi.single j (1 : ℤ)) := by
      intro j
      rw [toAdd_zpow, hu j, toAdd_ofAdd]
    simp_rw [this]
    rw [← pi_eq_sum_univ' (Multiplicative.toAdd (φ x))]
  set y : Λ := ∏ j, (u j) ^ (Multiplicative.toAdd (φ x) j) with hy
  have hφy : φ y = φ x := by
    rw [hφx, hy, map_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [map_zpow, hu j]
  have hχy : χ x = χ y := by
    have hd : x * y⁻¹ ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hφy, mul_inv_cancel]
    rw [hker, CommGroup.mem_torsion] at hd
    have := (isOfFinOrder_iff_eq_one _).mp (MonoidHom.isOfFinOrder χ hd)
    rw [map_mul, map_inv] at this
    rw [mul_eq_one_iff_eq_inv.mp this, inv_inv]
  have hχx : χ x = ∏ j, (χ (u j)) ^ (Multiplicative.toAdd (φ x) j) := by
    rw [hχy, hy, map_prod]
    exact Finset.prod_congr rfl (fun j _ => map_zpow χ (u j) _)
  rw [hχx, toAdd_prod, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [toAdd_zpow, Pi.smul_apply, smul_eq_mul]
  ring

/-- If `φ : Λ →* ℤ^b` is surjective with kernel the torsion subgroup of `Λ`, then for every
homomorphism `χ : Λ →* ℤ^b'` there is a constant `M` with `‖χ x‖₁ ≤ M * ‖φ x‖₁` for all `x`. -/
theorem exists_latticeNorm_hom_le {Λ : Type*} [CommGroup Λ] {b b' : ℕ}
    (φ : Λ →* Multiplicative (Fin b → ℤ)) (hker : φ.ker = CommGroup.torsion Λ)
    (hsurj : Function.Surjective φ) (χ : Λ →* Multiplicative (Fin b' → ℤ)) :
    ∃ M : ℝ, ∀ x : Λ,
      ∑ i, |((Multiplicative.toAdd (χ x) i : ℤ) : ℝ)| ≤
        M * ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| := by
  choose u hu using fun j : Fin b => hsurj (Multiplicative.ofAdd (Pi.single j (1 : ℤ)))
  set C : Fin b' → Fin b → ℤ := fun i j => Multiplicative.toAdd (χ (u j)) i
  have key : ∀ x : Λ, ∀ i : Fin b',
      Multiplicative.toAdd (χ x) i = ∑ j, C i j * Multiplicative.toAdd (φ x) j :=
    toAdd_apply_eq_sum_latticeCoord φ hker χ hu
  refine ⟨∑ j, ∑ i, |(C i j : ℝ)|, fun x => ?_⟩
  calc ∑ i, |((Multiplicative.toAdd (χ x) i : ℤ) : ℝ)|
      = ∑ i, |(∑ j, (C i j : ℝ) * ((Multiplicative.toAdd (φ x) j : ℤ) : ℝ))| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [key x i]
        push_cast
        ring_nf
    _ ≤ ∑ i, ∑ j, |(C i j : ℝ)| * |((Multiplicative.toAdd (φ x) j : ℤ) : ℝ)| := by
        apply Finset.sum_le_sum
        intro i _
        calc |∑ j, (C i j : ℝ) * (Multiplicative.toAdd (φ x) j : ℝ)|
            ≤ ∑ j, |(C i j : ℝ) * (Multiplicative.toAdd (φ x) j : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |(C i j : ℝ)| * |((Multiplicative.toAdd (φ x) j : ℤ) : ℝ)| :=
              Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ = ∑ j, (∑ i, |(C i j : ℝ)|) * |((Multiplicative.toAdd (φ x) j : ℤ) : ℝ)| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]
    _ ≤ ∑ j, (∑ i', ∑ i, |(C i i' : ℝ)|) * |((Multiplicative.toAdd (φ x) j : ℤ) : ℝ)| := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun i' => ∑ i, |(C i i' : ℝ)|)
          (fun _ _ => by positivity) (Finset.mem_univ j)
    _ = (∑ j, ∑ i, |(C i j : ℝ)|) * ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| := by
        rw [Finset.mul_sum]

/-- For a finitely generated subgroup `Γ` of `kˣ`, where `k` is a number field, there is a finite
set `S` of finite places of `k` such that `v x = 1` for every `x ∈ Γ` and every `v ∉ S`. -/
theorem exists_finset_finitePlace_eq_one {k : Type*} [Field k] [NumberField k]
    (Γ : Subgroup kˣ) (hΓ : Γ.FG) :
    ∃ S : Finset (NumberField.FinitePlace k), ∀ x ∈ Γ, ∀ v : NumberField.FinitePlace k,
      v ∉ S → v ((x : kˣ) : k) = 1 := by
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff Γ).1 hΓ
  classical
  have : Fintype T := hTfin.fintype
  set bad : Set (NumberField.FinitePlace k) :=
    ⋃ g ∈ T, Function.mulSupport (fun w : NumberField.FinitePlace k ↦ w ((g : kˣ) : k))
  have hbadfin : bad.Finite :=
    hTfin.biUnion fun g _ => NumberField.FinitePlace.hasFiniteMulSupport (Units.ne_zero g)
  refine ⟨hbadfin.toFinset, ?_⟩
  intro x hx v hv
  have hvbad : v ∉ bad := by rwa [Set.Finite.mem_toFinset] at hv
  have hgen : ∀ g ∈ T, v ((g : kˣ) : k) = 1 :=
    fun g hg => by_contra fun hne => hvbad (Set.mem_biUnion hg hne)
  have hxF : x ∈ Subgroup.closure T := hT ▸ hx
  rw [Subgroup.mem_closure_iff_of_fintype] at hxF
  obtain ⟨a, ha⟩ := hxF
  have key : v ((x : kˣ) : k) = ∏ g : T, v (((g : kˣ) : k)) ^ (a g) := by
    rw [ha]
    push_cast
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro g _
    rw [map_zpow₀]
  rw [key]
  apply Finset.prod_eq_one
  intro g _
  rw [hgen g g.2, one_zpow]

private theorem toAdd_list_prod_eq_sum {α : Type*} [AddMonoid α] (l : List (Multiplicative α)) :
    Multiplicative.toAdd l.prod = (l.map Multiplicative.toAdd).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.prod_cons, toAdd_mul, ih, List.map_cons, List.sum_cons]

private theorem list_prod_map_pow_eq {α M : Type*} [CommMonoid M] (l : List α) (f : α → M)
    (n : ℕ) :
    (l.map fun i ↦ f i ^ n).prod = (l.map f).prod ^ n := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, mul_pow]

/-- For an expanding `F` and `ν` as in `exists_pos_mul_le_latticeNorm`, no nonzero `ℕ`-combination
of the lattice coordinates `φ (ν s)`, `s ∈ F`, vanishes. -/
theorem sum_nsmul_latticeCoord_ne_zero {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] {F : Finset D}
    (hF : IsExpanding K (F : Set D)) {Λ : Type*} [CommGroup Λ] {b : ℕ}
    (φ : Λ →* Multiplicative (Fin b → ℤ)) (hker : φ.ker = CommGroup.torsion Λ)
    {M : Type*} [Monoid M] (ι : Λ →* M) (κ : K →* M) (hκ : Function.Injective κ)
    (ν : D → Λ) {p q : ℕ} (hq : 0 < q)
    (hν : ∀ s ∈ F, ι (ν s) ^ p = κ (reducedNormOf K D s) ^ q) (n : F → ℕ) (hn : n ≠ 0) :
    ∑ s, n s • Multiplicative.toAdd (φ (ν s)) ≠ 0 := by
  classical
  intro hsum
  set T : Finset F := Finset.univ.filter (fun s ↦ n s ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hn
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  have hl : T.toList ≠ [] := by simpa using hT.ne_empty
  set y : Λ := (T.toList.map fun s : F ↦ ν (s : D) ^ n s).prod
  have hφy : Multiplicative.toAdd (φ y) = ∑ s, n s • Multiplicative.toAdd (φ (ν s)) := by
    have h1 : Multiplicative.toAdd (φ y) =
        (T.toList.map fun s ↦ n s • Multiplicative.toAdd (φ (ν s))).sum := by
      simp only [y, map_list_prod, List.map_map]
      rw [toAdd_list_prod_eq_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun s _ ↦ ?_)
      simp only [Function.comp_apply, map_pow, toAdd_pow]
    rw [h1, Finset.sum_map_toList]
    refine Finset.sum_filter_of_ne fun s _ hs ↦ ?_
    exact fun h0 => hs (by simp [h0])
  have hy : y ∈ CommGroup.torsion Λ := by
    rw [← hker, MonoidHom.mem_ker]
    exact Multiplicative.toAdd.injective (hφy.trans hsum)
  obtain ⟨m, hm, hym⟩ := (CommGroup.mem_torsion y).mp hy |>.exists_pow_eq_one
  set z : D := (T.toList.map fun s : F ↦ (s : D) ^ n s).prod
  have hz : z ∈ Subsemigroup.closure (F : Set D) := by
    refine list_prod_mem_subsemigroupClosure _ (by simpa using hl) ?_
    simp only [List.mem_map]
    rintro _ ⟨s, hs, rfl⟩
    exact pow_mem_subsemigroupClosure (Subsemigroup.subset_closure s.2)
      (Nat.pos_of_ne_zero (by simpa [T] using hs))
  have hyp : ι (y ^ p) = κ (reducedNormOf K D z ^ q) := by
    have e1 : y ^ p = (T.toList.map fun s : F ↦ (ν (s : D) ^ p) ^ n s).prod := by
      simp only [y, ← list_prod_map_pow_eq]
      congr 1
      refine List.map_congr_left fun s _ ↦ ?_
      rw [← pow_mul, ← pow_mul, mul_comm]
    have e2 : reducedNormOf K D z ^ q =
        (T.toList.map fun s : F ↦ (reducedNormOf K D (s : D) ^ q) ^ n s).prod := by
      simp only [z, map_list_prod, List.map_map, ← list_prod_map_pow_eq]
      congr 1
      refine List.map_congr_left fun s _ ↦ ?_
      simp only [Function.comp_apply, map_pow]
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e1, e2, map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun s _ ↦ ?_
    simp only [Function.comp_apply, map_pow]
    rw [hν s s.2]
  have hκ1 : κ (reducedNormOf K D z ^ (q * m)) = κ 1 := by
    rw [pow_mul, map_pow, ← hyp, ← map_pow, ← pow_mul, mul_comm, pow_mul, hym, one_pow,
      map_one, map_one]
  exact hF.reducedNormOf_pow_ne_one hz (Nat.mul_pos hq hm) (hκ hκ1)

/-- **Comparing lengths.** Let `F` be expanding, `ν : D → Λ` assign to each letter an element of a
commutative group with `ι (ν s) ^ p = κ (Nrd s) ^ q` (`p, q > 0`) for an injective `κ`, and `φ`
lattice coordinates on `Λ` modulo torsion. Then `c ∑ eᵢ ≤ ‖φ (∏ ν(sᵢ) ^ eᵢ)‖₁` for every block
expression `∏ sᵢ ^ eᵢ` over `F`. -/
theorem exists_pos_mul_le_latticeNorm {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] {F : Finset D}
    (hF : IsExpanding K (F : Set D)) {Λ : Type*} [CommGroup Λ] {b : ℕ}
    (φ : Λ →* Multiplicative (Fin b → ℤ)) (hker : φ.ker = CommGroup.torsion Λ)
    {M : Type*} [Monoid M] (ι : Λ →* M) (κ : K →* M) (hκ : Function.Injective κ)
    (ν : D → Λ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hν : ∀ s ∈ F, ι (ν s) ^ p = κ (reducedNormOf K D s) ^ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (z : D) (w : List (D × ℕ)), IsBlockExpression (F : Set D) z w →
      c * ((w.map Prod.snd).sum : ℝ) ≤
        ∑ i, |((Multiplicative.toAdd (φ (w.map fun r ↦ ν r.1 ^ r.2).prod) i : ℤ) : ℝ)| := by
  classical
  set v : F → Fin b → ℤ := fun s ↦ Multiplicative.toAdd (φ (ν s))
  have hv : ∀ n : F → ℕ, n ≠ 0 → ∑ s, n s • v s ≠ 0 :=
    sum_nsmul_latticeCoord_ne_zero hF φ hker ι κ hκ ν hq hν
  obtain ⟨c, hc, hcn⟩ := exists_pos_mul_sum_le_norm_sum v hv
  refine ⟨c, hc, fun z w hw ↦ ?_⟩
  set n : F → ℕ := fun s ↦ ((w.filter fun r ↦ r.1 = (s : D)).map Prod.snd).sum
  have key : ∀ w : List (D × ℕ), (∀ r ∈ w, r.1 ∈ F) →
      Multiplicative.toAdd (φ (w.map fun r ↦ ν r.1 ^ r.2).prod) =
          ∑ s : F, ((w.filter fun r ↦ r.1 = (s : D)).map Prod.snd).sum • v s ∧
        ((w.map Prod.snd).sum : ℝ) =
          ∑ s : F, (((w.filter fun r ↦ r.1 = (s : D)).map Prod.snd).sum : ℝ) := by
    intro w hw
    induction w with
    | nil => simp
    | cons r w ih =>
      obtain ⟨ih1, ih2⟩ := ih fun r' hr' ↦ hw r' (List.mem_cons_of_mem _ hr')
      have hr : r.1 ∈ F := hw r List.mem_cons_self
      have hfil : ∀ s : F, (((r :: w).filter fun r ↦ r.1 = (s : D)).map Prod.snd).sum =
          (if (⟨r.1, hr⟩ : F) = s then r.2 else 0) +
            ((w.filter fun r ↦ r.1 = (s : D)).map Prod.snd).sum := by
        intro s
        rw [List.filter_cons]
        by_cases h : r.1 = (s : D)
        · simp [h]
        · have : (⟨r.1, hr⟩ : F) ≠ s := fun h' ↦ h (congrArg Subtype.val h')
          simp [h, this]
      simp only [hfil, add_smul, Finset.sum_add_distrib, Nat.cast_add, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Nat.cast_ite, Nat.cast_zero]
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, map_mul, toAdd_mul, ih1, map_pow, toAdd_pow]
      · rw [List.map_cons, List.sum_cons, Nat.cast_add, ih2]
  obtain ⟨k1, k2⟩ := key w fun r hr ↦ (hw.1 r hr).1
  rw [k1, k2]
  exact hcn n

/-- The lattice norm of a product is at most the sum of the lattice norms. -/
theorem latticeNorm_list_prod_le {Λ : Type*} [CommGroup Λ] {b : ℕ}
    (φ : Λ →* Multiplicative (Fin b → ℤ)) (l : List Λ) :
    ∑ i, |((Multiplicative.toAdd (φ l.prod) i : ℤ) : ℝ)| ≤
      (l.map fun x ↦ ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)|).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, map_mul, toAdd_mul, List.map_cons, List.sum_cons]
    refine le_trans ?_ (add_le_add_right ih _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Pi.add_apply, Int.cast_add]
    exact abs_add_le _ _

/-- The lattice norm of `x ^ n` is `n` times the lattice norm of `x`. -/
theorem latticeNorm_pow {Λ : Type*} [CommGroup Λ] {b : ℕ}
    (φ : Λ →* Multiplicative (Fin b → ℤ)) (x : Λ) (n : ℕ) :
    ∑ i, |((Multiplicative.toAdd (φ (x ^ n)) i : ℤ) : ℝ)| =
      n * ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| := by
  rw [map_pow, toAdd_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [abs_mul]

end BlockCountsUnitEquation

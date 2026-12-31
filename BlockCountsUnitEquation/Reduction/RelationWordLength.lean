/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Reduction.RelationSpecialize
public import BlockCountsUnitEquation.Reduction.Splitting
public import BlockCountsUnitEquation.Reduction.Heights

/-!
# Comparing the word lengths of the two sides of a solution

* For `0 ∉ F`, the total exponent of any block expression of `f ∈ ⟨F⟩` is `O(ℓ_F f)`: both are
  comparable to the lattice norm of `Nrd(f)`. Without `0 ∉ F` this fails: `0 ^ e` is a block
  expression of `0` over `{0}` for every `e > 0`, while `ℓ_{0}(0) = 1`.
* `ℓ_G(g) ≪ 1 + ℓ_F(f)` for a solution: conjugating by `a'` and taking reduced norms,
  `det (1 − ρ(a' a) ρ(f)) = Nrd(b b') Nrd(g)`; after specialization the left side has height
  `O(1 + ℓ_F f)` and the right side height `≫ ℓ_G(g) − O(1)`.

## Main results

* `exists_blockExpression_length_le_wordLength_of_zero_notMem`: for `0 ∉ F`, every block
  expression of `f` has total exponent at most `C ℓ_F(f)`.
* `exists_wordLength_right_le_aux`: for every solution `(f, g)`, `ℓ_G(g) ≤ C (1 + ℓ_F(f))`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open NumberField Height Matrix Algebra.IsCentralSimple Module

variable {K D : Type} [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D]

section Helpers

variable {M : Type*} [Monoid M] {S : Set M}

/-- A block expression of `z` expands to a list of letters of `S` with product `z` and length the
total exponent. -/
theorem exists_letterList_of_isBlockExpression {z : M} {w : List (M × ℕ)}
    (hw : IsBlockExpression S z w) :
    ∃ l : List M, (∀ x ∈ l, x ∈ S) ∧ l.prod = z ∧ l.length = (w.map Prod.snd).sum := by
  induction w generalizing z with
  | nil => exact ⟨[], by simp, by simpa using hw.2, by simp⟩
  | cons p w ih =>
    obtain ⟨l, hlS, hl, hlen⟩ := ih (z := (w.map fun p ↦ p.1 ^ p.2).prod)
      ⟨fun q hq ↦ hw.1 q (List.mem_cons_of_mem _ hq), rfl⟩
    refine ⟨List.replicate p.2 p.1 ++ l, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]
        exact (hw.1 p List.mem_cons_self).1
      · exact hlS x hx
    · rw [List.prod_append, List.prod_replicate, hl, ← hw.2]
      simp
    · simp [hlen]

/-- If `ι ∘ ν` agrees with a monoid hom `χ` on the letters, then `ι` maps the product of the
`ν`-values along a block expression of `z` to `χ z`. -/
theorem map_list_prod_pow_eq_of_isBlockExpression {Λ N : Type*} [Monoid Λ] [Monoid N]
    (ι : Λ →* N) (χ : M →* N) (ν : M → Λ) (hν : ∀ s ∈ S, ι (ν s) = χ s) {z : M}
    {w : List (M × ℕ)} (hw : IsBlockExpression S z w) :
    ι (w.map fun r ↦ ν r.1 ^ r.2).prod = χ z := by
  rw [map_eq_of_isBlockExpression χ hw, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r hr ↦ ?_
  simp [map_pow, hν r.1 (hw.1 r hr).1]

omit [Monoid M] in
/-- The lattice norm of the product of the `ν`-values along a list of blocks is at most `B` times
the total exponent, if each letter has lattice norm at most `B`. -/
theorem latticeNorm_list_prod_pow_le {Λ : Type*} [CommGroup Λ] {b : ℕ}
    (φ : Λ →* Multiplicative (Fin b → ℤ)) (ν : M → Λ) {B : ℝ}
    (hB : ∀ s ∈ S, ∑ i, |((Multiplicative.toAdd (φ (ν s)) i : ℤ) : ℝ)| ≤ B)
    {w : List (M × ℕ)} (hw : ∀ p ∈ w, p.1 ∈ S) :
    ∑ i, |((Multiplicative.toAdd (φ (w.map fun r ↦ ν r.1 ^ r.2).prod) i : ℤ) : ℝ)| ≤
      B * ((w.map Prod.snd).sum : ℝ) := by
  refine (latticeNorm_list_prod_le φ _).trans ?_
  induction w with
  | nil => simp
  | cons p w ih =>
    simp only [List.map_cons, List.sum_cons, latticeNorm_pow, Nat.cast_add, mul_add]
    linarith [mul_le_mul_of_nonneg_left (hB p.1 (hw p List.mem_cons_self)) (Nat.cast_nonneg p.2),
      ih fun q hq ↦ hw q (List.mem_cons_of_mem _ hq)]

end Helpers

/-- The reduced norm of a nonzero element of `D` is nonzero. -/
theorem reducedNormOf_ne_zero_of_ne_zero {z : D} (hz : z ≠ 0) : reducedNormOf K D z ≠ 0 := by
  intro h
  have := map_mul (reducedNormOf K D) z z⁻¹
  rw [mul_inv_cancel₀ hz, map_one, h, zero_mul] at this
  exact one_ne_zero this

/-- Every block expression of `f ∈ ⟨F⟩` has total exponent `≤ C ℓ_F(f)`, for `0 ∉ F`. -/
theorem exists_blockExpression_length_le_wordLength_of_zero_notMem {F : Finset D}
    (hF : IsExpanding K (F : Set D)) (h0 : (0 : D) ∉ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : D, ∀ w : List (D × ℕ), IsBlockExpression (F : Set D) f w →
      ((w.map Prod.snd).sum : ℝ) ≤ C * wordLength (F : Set D) f := by
  classical
  have hN : ∀ s ∈ F, reducedNormOf K D s ≠ 0 := fun s hs ↦
    reducedNormOf_ne_zero_of_ne_zero fun h ↦ h0 (h ▸ hs)
  let u : F → Kˣ := fun s ↦ Units.mk0 _ (hN s s.2)
  let Λ : Subgroup Kˣ := Subgroup.closure (Set.range u)
  have hΛfg : Λ.FG := (Subgroup.fg_iff _).2 ⟨_, rfl, Set.finite_range u⟩
  have : Group.FG Λ := (Group.fg_iff_subgroup_fg Λ).2 hΛfg
  obtain ⟨b, φ, hker, -⟩ := exists_latticeCoordinates Λ
  let ν : D → Λ := fun s ↦
    if h : s ∈ F then ⟨u ⟨s, h⟩, Subgroup.subset_closure ⟨⟨s, h⟩, rfl⟩⟩ else 1
  let ι : Λ →* K := (Units.coeHom K).comp Λ.subtype
  have hι : Function.Injective ι := fun x y h ↦ Subtype.ext (Units.ext h)
  have hν : ∀ s ∈ (F : Set D), ι (ν s) = reducedNormOf K D s := fun s hs ↦ by
    simp [ν, ι, u, Finset.mem_coe.1 hs]
  obtain ⟨c, hc, hcw⟩ := exists_pos_mul_le_latticeNorm hF φ hker ι (MonoidHom.id K)
    Function.injective_id ν one_pos one_pos (fun s hs ↦ by rw [pow_one, pow_one, hν s hs]; rfl)
  set B : ℝ := ∑ s ∈ F, ∑ i, |((Multiplicative.toAdd (φ (ν s)) i : ℤ) : ℝ)|
  have hB : ∀ s ∈ (F : Set D), ∑ i, |((Multiplicative.toAdd (φ (ν s)) i : ℤ) : ℝ)| ≤ B :=
    fun s hs ↦ Finset.single_le_sum
      (f := fun s ↦ ∑ i, |((Multiplicative.toAdd (φ (ν s)) i : ℤ) : ℝ)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_coe.1 hs)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨B / c, div_nonneg hB0 hc.le, fun f w hw ↦ ?_⟩
  obtain ⟨w₀, hw₀, hlen⟩ : ∃ w₀, IsBlockExpression (F : Set D) f w₀ ∧
      (w₀.map Prod.snd).sum = wordLength (F : Set D) f :=
    Nat.sInf_mem (s := {l | ∃ w, IsBlockExpression (F : Set D) f w ∧ (w.map Prod.snd).sum = l})
      ⟨_, w, hw, rfl⟩
  have heq : (w.map fun r ↦ ν r.1 ^ r.2).prod = (w₀.map fun r ↦ ν r.1 ^ r.2).prod :=
    hι (by rw [map_list_prod_pow_eq_of_isBlockExpression ι _ ν hν hw,
      map_list_prod_pow_eq_of_isBlockExpression ι _ ν hν hw₀])
  have h1 := hcw f w hw
  rw [heq] at h1
  have h2 := latticeNorm_list_prod_pow_le φ ν hB fun p hp ↦ (hw₀.1 p hp).1
  rw [hlen] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- Matrices over `E` whose entries, for indices in `S`, lie in a subalgebra `R` lift to matrices
over `R` on `S`. -/
theorem exists_mapMatrix_val_eq {α A E n : Type*} [CommSemiring A] [Semiring E] [Algebra A E]
    [Fintype n] [DecidableEq n] (R : Subalgebra A E) (S : Finset α) (ρ : α → Matrix n n E)
    (h : ∀ s ∈ S, ∀ i j, ρ s i j ∈ R) :
    ∃ ρR : α → Matrix n n R, ∀ s ∈ S, (R.val : R →+* E).mapMatrix (ρR s) = ρ s := by
  classical
  refine ⟨fun s ↦ if hs : s ∈ S then Matrix.of fun i j ↦ ⟨ρ s i j, h s hs i j⟩ else 0,
    fun s hs ↦ ?_⟩
  ext i j
  simp only [hs, ↓reduceDIte]
  rfl

/-- After specializing by `τ` to a number field, `det (1 - M y * ∏ M xᵢ)` has height
`O(1 + n)` for words `x₁ ⋯ xₙ` over a finite alphabet `S`. -/
theorem exists_logHeight₁_det_one_sub_mul_map_list_prod_le {α R : Type*} {k : Type} [CommRing R]
    [Field k] [NumberField k] {d : ℕ} (τ : R →+* k) (S : Finset α)
    (M : α → Matrix (Fin d) (Fin d) R) (y : α) :
    ∃ C : ℝ, ∀ l : List α, (∀ x ∈ l, x ∈ S) →
      logHeight₁ (τ (1 - M y * (l.map M).prod).det) ≤ C * (1 + l.length) := by
  classical
  obtain ⟨C, hC⟩ := exists_logHeight₁_det_one_sub_mul_list_prod_le
    (S.image fun s ↦ τ.mapMatrix (M s)) (τ.mapMatrix (M y))
  refine ⟨C, fun l hl ↦ ?_⟩
  have := hC (l.map fun s ↦ τ.mapMatrix (M s)) fun N hN ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hN
    exact Finset.mem_image_of_mem _ (hl x hx)
  rw [List.length_map] at this
  rw [RingHom.map_det, map_sub, map_one, map_mul, map_list_prod, List.map_map]
  exact this

/-- Lifts `ρR` to a subalgebra `R` of the values of a ring hom `ρ` compute `det ρ (1 - y * l.prod)`
inside `R`. -/
theorem val_det_one_sub_mul_list_prod_eq {Q A E n Fρ : Type*} [Ring Q] [CommRing A] [CommRing E]
    [Algebra A E] [Fintype n] [DecidableEq n] {R : Subalgebra A E}
    [FunLike Fρ Q (Matrix n n E)] [RingHomClass Fρ Q (Matrix n n E)] (ρ : Fρ) {S : Finset Q}
    {ρR : Q → Matrix n n R} (hρR : ∀ s ∈ S, (R.val : R →+* E).mapMatrix (ρR s) = ρ s)
    {y : Q} (hy : y ∈ S) {l : List Q} (hl : ∀ x ∈ l, x ∈ S) :
    (R.val : R →+* E) (1 - ρR y * (l.map ρR).prod).det = (ρ (1 - y * l.prod)).det := by
  rw [RingHom.map_det, map_sub, map_one, map_mul, map_list_prod, List.map_map, hρR y hy, map_sub,
    map_one, map_mul ρ y, map_list_prod]
  congr 3
  exact congrArg List.prod (List.map_congr_left fun x hx ↦ hρR x (hl x hx))

omit [CharZero K] in
/-- If the reduced norms of the letters of an expanding `G` lift to `Λ ≤ Rˣ`, then the reduced
norm of every `g ∈ ⟨G⟩` lifts to some `x ∈ Λ` with `c ℓ_G(g) ≤ ‖φ x‖₁`. -/
theorem exists_pos_mul_wordLength_le_latticeNorm {E : Type} [Field E] [CharZero E] [Algebra K E]
    {R : Subalgebra ℚ E} {Λ : Subgroup Rˣ} {b : ℕ} (φ : Λ →* Multiplicative (Fin b → ℤ))
    (hker : φ.ker = CommGroup.torsion Λ) {G : Finset D} (hG : IsExpanding K (G : Set D))
    (hX : ∀ s ∈ G, ∃ u ∈ Λ, ((u : R) : E) = algebraMap K E (reducedNormOf K D s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ g ∈ Subsemigroup.closure (G : Set D), ∃ x : Λ,
      (((x : Rˣ) : R) : E) = algebraMap K E (reducedNormOf K D g) ∧
        c * (wordLength (G : Set D) g : ℝ) ≤ ∑ i, |((Multiplicative.toAdd (φ x) i : ℤ) : ℝ)| := by
  classical
  choose ν₀ hν₀Λ hν₀ using hX
  let ν : D → Λ := fun s ↦ if h : s ∈ G then ⟨ν₀ s h, hν₀Λ s h⟩ else 1
  let ι : Λ →* E := (R.val : R →+* E).toMonoidHom.comp ((Units.coeHom R).comp Λ.subtype)
  have hν : ∀ s ∈ (G : Set D),
      ι (ν s) = ((algebraMap K E).toMonoidHom.comp (reducedNormOf K D)) s := fun s hs ↦ by
    simp only [ν, Finset.mem_coe.1 hs, ↓reduceDIte]
    exact hν₀ s hs
  obtain ⟨c, hc, hcw⟩ := exists_pos_mul_le_latticeNorm hG φ hker ι (algebraMap K E).toMonoidHom
    (algebraMap K E).injective ν one_pos one_pos fun s hs ↦ by
      rw [pow_one, pow_one, hν s hs]
      rfl
  refine ⟨c, hc, fun g hg ↦ ?_⟩
  obtain ⟨w, hw, hl⟩ := exists_isBlockExpression_wordLength hg
  refine ⟨(w.map fun r ↦ ν r.1 ^ r.2).prod, ?_, ?_⟩
  · exact map_list_prod_pow_eq_of_isBlockExpression ι _ ν hν hw
  · rw [← hl]
    exact hcw g w hw

private theorem le_div_mul_abs_add_abs_mul {c C₀ H C₁ t y : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (ht : 0 ≤ t) (h : c * y ≤ C₀ * (H + C₁ * (1 + t))) :
    y ≤ C₀ / c * (|H| + |C₁|) * (1 + t) := by
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
  nlinarith [mul_nonneg (abs_nonneg H) ht, le_abs_self H,
    mul_nonneg (sub_nonneg.2 (le_abs_self C₁)) (add_nonneg zero_le_one ht)]

/-- `ℓ_G(g) ≤ C (1 + ℓ_F(f))` for every solution. -/
theorem exists_wordLength_right_le_aux (hK : HasHeightSpecializations K) {F G : Finset D}
    {a a' b b' : D} (hdat : IsBlockDatum K F G a a' b b') :
    ∃ C : ℝ, ∀ p ∈ solutionSet (F : Set D) G a a' b b',
      (wordLength (G : Set D) p.2 : ℝ) ≤ C * (1 + wordLength (F : Set D) p.1) := by
  classical
  obtain ⟨E, _, _, _, _, ρ, hρ, -⟩ := exists_splitting_diagonalization K D ∅
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hN : ∀ z : D, z ≠ 0 → algebraMap K E (reducedNormOf K D z) ≠ 0 := fun z hz ↦
    (map_ne_zero _).2 (reducedNormOf_ne_zero_of_ne_zero hz)
  set X : Finset E := G.image (fun s ↦ algebraMap K E (reducedNormOf K D s)) ∪
    {algebraMap K E (reducedNormOf K D (b * b'))} with hXdef
  have hX : (0 : E) ∉ X := by
    simp only [hXdef, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or,
      not_exists, not_and]
    exact ⟨fun s hs h ↦ hN s (fun h' ↦ hdat.zero_notMem_right (h' ▸ hs)) h,
      fun h ↦ hN _ (mul_ne_zero hdat.b_ne_zero hdat.b'_ne_zero) h.symm⟩
  obtain ⟨R, k, _, _, τ, Λ, nb, φ, C₀, -, hY, hX', hker, -, hC₀, hcomp, -⟩ :=
    exists_relationSpecialization hK E X ((insert (a' * a) F).biUnion fun s ↦
      Finset.univ.image fun ij : Fin (degree K D) × Fin (degree K D) ↦ ρ s ij.1 ij.2) hX
  obtain ⟨ρR, hρR⟩ := exists_mapMatrix_val_eq R (insert (a' * a) F) ρ fun s hs i j ↦
    hY _ (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)
  obtain ⟨C₁, hC₁⟩ := exists_logHeight₁_det_one_sub_mul_map_list_prod_le τ F ρR (a' * a)
  obtain ⟨c, hc, hcw⟩ := exists_pos_mul_wordLength_le_latticeNorm (R := R) φ hker
    hdat.expanding_right fun s hs ↦ hX' _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
  obtain ⟨u₀', hu₀mem, hu₀⟩ := hX' (algebraMap K E (reducedNormOf K D (b * b')))
    (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  set u₀ : Λ := ⟨u₀', hu₀mem⟩
  set H₀ : ℝ := logHeight₁ (τ (((u₀⁻¹ : Λ) : Rˣ) : R))
  refine ⟨C₀ / c * (|H₀| + |C₁|), fun p hp ↦ ?_⟩
  obtain ⟨hf, hg, heq⟩ := hp
  obtain ⟨wf, hwf, hlf⟩ := exists_isBlockExpression_wordLength hf
  obtain ⟨l, hlF, hlprod, hllen⟩ := exists_letterList_of_isBlockExpression hwf
  rw [hlf] at hllen
  set δ : R := (1 - ρR (a' * a) * (l.map ρR).prod).det
  have hδE : ((δ : R) : E) = algebraMap K E (reducedNormOf K D (b * b')) *
      algebraMap K E (reducedNormOf K D p.2) := by
    rw [← map_mul, ← reducedNormOf_one_sub_mul_eq K hdat.a'_ne_zero heq, hρ, ← hlprod]
    exact val_det_one_sub_mul_list_prod_eq ρ hρR (Finset.mem_insert_self _ _)
      fun x hx ↦ Finset.mem_insert_of_mem (hlF x hx)
  have hhδ : logHeight₁ (τ δ) ≤ C₁ * (1 + wordLength (F : Set D) p.1) := by
    rw [← hllen]
    exact hC₁ l hlF
  obtain ⟨x, hx, hlow⟩ := hcw p.2 hg
  have hδR : (((u₀ * x : Λ) : Rˣ) : R) = δ := by
    apply Subtype.val_injective
    rw [hδE, ← hu₀, ← hx]
    rfl
  have hxR : (((x : Λ) : Rˣ) : R) = (((u₀⁻¹ : Λ) : Rˣ) : R) * δ := by
    rw [← hδR, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel_left]
  have hhx : logHeight₁ (τ (((x : Λ) : Rˣ) : R)) ≤
      H₀ + C₁ * (1 + wordLength (F : Set D) p.1) := by
    rw [hxR, map_mul]
    exact (logHeight₁_mul_le _ _).trans (by linarith)
  exact le_div_mul_abs_add_abs_mul hc hC₀.le (Nat.cast_nonneg _)
    (hlow.trans ((hcomp x).2.trans (mul_le_mul_of_nonneg_left hhx hC₀.le)))

end BlockCountsUnitEquation

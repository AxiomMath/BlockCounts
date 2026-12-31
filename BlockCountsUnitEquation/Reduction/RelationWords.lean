/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Defs.BlockBound
public import BlockCountsUnitEquation.Defs.Expanding

/-!
# Words, block expressions and solutions of the unit equation

Membership in `⟨S⟩` as a nonempty product, attainment of `ℓ_S` and `B_S`, the image of a block
expression under a monoid hom, `1 ∉ ⟨S⟩` for expanding `S`, and the symmetry of the unit equation.
-/

@[expose] public section

namespace BlockCountsUnitEquation

section Monoid

variable {M : Type*} [Monoid M] {S : Set M}

/-- The product of a nonempty list of elements of `⟨S⟩` lies in `⟨S⟩`. -/
theorem list_prod_mem_subsemigroupClosure (l : List M) (hl : l ≠ [])
    (h : ∀ x ∈ l, x ∈ Subsemigroup.closure S) : l.prod ∈ Subsemigroup.closure S := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    simp only [List.mem_cons] at h
    have ha : a ∈ Subsemigroup.closure S := h a (Or.inl rfl)
    rcases eq_or_ne t [] with ht | ht
    · subst ht; simpa using ha
    · have hprod : t.prod ∈ Subsemigroup.closure S :=
        ih ht (fun x hx => h x (Or.inr hx))
      simpa [List.prod_cons] using MulMemClass.mul_mem ha hprod

/-- A positive power of an element of `⟨S⟩` lies in `⟨S⟩`. -/
theorem pow_mem_subsemigroupClosure {x : M} (hx : x ∈ Subsemigroup.closure S) {n : ℕ}
    (hn : 0 < n) : x ^ n ∈ Subsemigroup.closure S := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simpa using hx
    · rw [pow_succ]
      exact Subsemigroup.mul_mem (Subsemigroup.closure S) (ih hk) hx

/-- Every element of `⟨S⟩` is the product of a nonempty list of elements of `S`. -/
theorem exists_list_of_mem_subsemigroupClosure {z : M} (hz : z ∈ Subsemigroup.closure S) :
    ∃ l : List M, l ≠ [] ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = z := by
  refine Subsemigroup.closure_induction ?_ ?_ hz
  · intro x hx
    exact ⟨[x], by simp, fun a ha => List.mem_singleton.1 ha ▸ hx, by simp⟩
  · intro x y hx hy ⟨l1, hl1ne, hl1mem, hl1prod⟩ ⟨l2, hl2ne, hl2mem, hl2prod⟩
    refine ⟨l1 ++ l2, ?_, ?_, ?_⟩
    · exact fun h ↦ hl1ne (List.append_eq_nil_iff.1 h).1
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      exacts [hl1mem a h, hl2mem a h]
    · rw [List.prod_append, hl1prod, hl2prod]

/-- A list of letters of `S`, each with exponent `1`, is a block expression of its product. -/
theorem isBlockExpression_map_one {l : List M} (h : ∀ x ∈ l, x ∈ S) :
    IsBlockExpression S l.prod (l.map (·, 1)) := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact ⟨h x hx, Nat.one_pos⟩
  · simp [List.map_map, Function.comp_def]

/-- An element of `⟨S⟩` has a block expression realizing `ℓ_S`. -/
theorem exists_isBlockExpression_wordLength {z : M} (hz : z ∈ Subsemigroup.closure S) :
    ∃ w, IsBlockExpression S z w ∧ (w.map Prod.snd).sum = wordLength S z := by
  obtain ⟨l, -, hlS, rfl⟩ := exists_list_of_mem_subsemigroupClosure hz
  exact Nat.sInf_mem (s := {l' | ∃ w, IsBlockExpression S l.prod w ∧ (w.map Prod.snd).sum = l'})
    ⟨_, _, isBlockExpression_map_one hlS, rfl⟩

/-- An element of `⟨S⟩` has a block expression realizing `B_S`. -/
theorem exists_isBlockExpression_blockCount {z : M} (hz : z ∈ Subsemigroup.closure S) :
    ∃ w, IsBlockExpression S z w ∧ w.length = blockCount S z := by
  obtain ⟨l, -, hlS, rfl⟩ := exists_list_of_mem_subsemigroupClosure hz
  exact Nat.sInf_mem (s := {r | ∃ w, IsBlockExpression S l.prod w ∧ w.length = r})
    ⟨_, _, isBlockExpression_map_one hlS, rfl⟩

/-- `ℓ_S z` is at most the total exponent of any block expression of `z`. -/
theorem wordLength_le_of_isBlockExpression {z : M} {w : List (M × ℕ)}
    (hw : IsBlockExpression S z w) : wordLength S z ≤ (w.map Prod.snd).sum :=
  Nat.sInf_le ⟨w, hw, rfl⟩

/-- A nonempty block expression is a product in `⟨S⟩`. -/
theorem mem_subsemigroupClosure_of_isBlockExpression {z : M} {w : List (M × ℕ)}
    (hw : IsBlockExpression S z w) (hne : w ≠ []) : z ∈ Subsemigroup.closure S := by
  rw [← hw.2]
  refine list_prod_mem_subsemigroupClosure _ (by simpa using hne) fun x hx ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact pow_mem_subsemigroupClosure (Subsemigroup.subset_closure (hw.1 p hp).1) (hw.1 p hp).2

/-- The image of a block expression under a monoid hom. -/
theorem map_eq_of_isBlockExpression {N : Type*} [Monoid N] (χ : M →* N) {z : M}
    {w : List (M × ℕ)} (hw : IsBlockExpression S z w) :
    χ z = (w.map fun p ↦ χ p.1 ^ p.2).prod := by
  rw [← hw.2, map_list_prod, List.map_map]
  simp [Function.comp_def, map_pow]

/-- If `1 ∉ ⟨S⟩` then every block count in `⟨S⟩` is positive. -/
theorem blockCount_pos {z : M} (hz : z ∈ Subsemigroup.closure S)
    (h1 : (1 : M) ∉ Subsemigroup.closure S) : 0 < blockCount S z := by
  obtain ⟨w, hw, hlen⟩ := exists_isBlockExpression_blockCount hz
  rw [← hlen, List.length_pos_iff]
  rintro rfl
  have : z = 1 := by simpa using hw.2.symm
  exact h1 (this ▸ hz)

end Monoid

/-- If `S` is expanding over `K`, then `1 ∉ ⟨S⟩`. -/
theorem one_notMem_closure_of_isExpanding {K D : Type*} [Field K] [Ring D] [Algebra K D]
    {S : Set D} (hS : IsExpanding K S) : (1 : D) ∉ Subsemigroup.closure S := by
  intro h
  apply hS 1 h
  rw [LinearMap.mulLeft_one, LinearMap.det_id]

/-- In a division ring, if `0 ∉ S` then every element of `⟨S⟩` is nonzero. -/
theorem ne_zero_of_mem_closure {D : Type*} [DivisionRing D] {S : Set D} (h0 : (0 : D) ∉ S)
    {z : D} (hz : z ∈ Subsemigroup.closure S) : z ≠ 0 := by
  induction hz using Subsemigroup.closure_induction with
  | mem x hx => exact fun h ↦ h0 (h ▸ hx)
  | mul x y _ _ hx hy => exact mul_ne_zero hx hy

section MinimalSubfamily

/-- The smallest vanishing subfamily containing a nonzero term is minimal (unfolded form of
`IsMinimalVanishingSum`). -/
theorem exists_minimal_vanishing_subfamily {M ι : Type*} [AddCommGroup M] [Fintype ι]
    (a : ι → M) (ha : ∑ i, a i = 0) {i₀ : ι} (hi₀ : a i₀ ≠ 0) :
    ∃ s : Finset ι, i₀ ∈ s ∧
      ((∀ i : s, a i ≠ 0) ∧ ∑ i : s, a i = 0 ∧
        ∀ t : Finset s, t.Nonempty → t ≠ Finset.univ → ∑ i ∈ t, a i ≠ 0) := by
  classical
  have hzero : (Finset.univ.filter (fun i => a i ≠ 0)).sum a = 0 := by
    rw [Finset.sum_filter_ne_zero, ha]
  set P : Finset ι → Prop := fun s => i₀ ∈ s ∧ (∀ i ∈ s, a i ≠ 0) ∧ s.sum a = 0 with hP
  have hne : (Finset.univ.filter (fun i => a i ≠ 0)) ∈ (Finset.univ.powerset).filter P := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, hP]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨Finset.mem_univ i₀, hi₀⟩
    · exact fun _ hi => hi.2
    · simpa using hzero
  obtain ⟨s, hs, hmin⟩ :=
    (Finset.univ.powerset.filter P).exists_min_image Finset.card ⟨_, hne⟩
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hs
  obtain ⟨hi0, hnz, hsum⟩ := hs
  refine ⟨s, hi0, fun i => hnz i i.2, ?_, ?_⟩
  · simpa [Finset.sum_attach] using hsum
  intro t htnonempty htne hcontra
  set u : Finset ι := t.map ⟨Subtype.val, Subtype.val_injective⟩ with hu
  have husub : u ⊆ s := by
    intro x hx
    rw [hu, Finset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact y.2
  have hsumu : u.sum a = 0 := by
    rw [hu, Finset.sum_map]
    exact hcontra
  by_cases hi0u : i₀ ∈ u
  · have hcard : u.card < s.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨husub, ?_⟩
      intro hcontra2
      apply htne
      apply Finset.eq_univ_of_forall
      intro x
      have hxs : x.1 ∈ u := by rw [hcontra2]; exact x.2
      obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 hxs
      exact Subtype.ext hyx ▸ hy
    have hvalid : u ∈ (Finset.univ.powerset).filter P := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, hP]
      refine ⟨hi0u, fun i hi => hnz i (husub hi), hsumu⟩
    exact absurd (hmin u hvalid) (not_le.mpr hcard)
  · set v : Finset ι := s \ u with hv
    have hi0v : i₀ ∈ v := Finset.mem_sdiff.mpr ⟨hi0, hi0u⟩
    have hvnz : ∀ i ∈ v, a i ≠ 0 := fun i hi => hnz i (Finset.mem_sdiff.mp hi).1
    have hvsum : v.sum a = 0 := by
      rw [hv, Finset.sum_sdiff_eq_sub husub, hsum, hsumu, sub_zero]
    have hvcard : v.card < s.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro hcontra2
      have huempty : u = ∅ := disjoint_self.mp
        ((Finset.sdiff_eq_self_iff_disjoint.mp hcontra2).mono_left husub)
      exact (htnonempty.map (f := ⟨Subtype.val, Subtype.val_injective⟩)).ne_empty huempty
    have hvalid : v ∈ (Finset.univ.powerset).filter P := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, hP]
      exact ⟨hi0v, hvnz, hvsum⟩
    exact absurd (hmin v hvalid) (not_le.mpr hvcard)

/-- Minimal vanishing sums (unfolded) transport along an equivalence of index types. -/
theorem minimalVanishing_comp_equiv {M ι κ : Type*} [AddCommMonoid M] [Fintype ι] [Fintype κ]
    (a : ι → M) (e : κ ≃ ι)
    (h : (∀ i, a i ≠ 0) ∧ ∑ i, a i = 0 ∧
      ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0) :
    (∀ i, a (e i) ≠ 0) ∧ ∑ i, a (e i) = 0 ∧
      ∀ s : Finset κ, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a (e i) ≠ 0 := by
  classical
  obtain ⟨hne, hsum, hsub⟩ := h
  refine ⟨fun i => hne _, ?_, ?_⟩
  · rw [← hsum]
    exact Equiv.sum_comp e a
  · intro s hne' hsne
    have himg : (s.image e).Nonempty := hne'.image e
    have hne_univ : s.image e ≠ Finset.univ := by
      intro hc
      apply hsne
      have := Finset.image_inj e.injective (s := s) (t := Finset.univ)
      rw [hc, Finset.image_univ_equiv e] at this
      exact this.mp rfl
    have := hsub (s.image e) himg hne_univ
    rwa [Finset.sum_image (fun x _ y _ hxy => e.injective hxy)] at this

end MinimalSubfamily

section Swap

variable {D : Type*} [Ring D]

/-- `(g, f)` solves `b g b' + a f a' = 1` in `⟨G⟩ × ⟨F⟩` if and only if `(f, g)` solves
`a f a' + b g b' = 1` in `⟨F⟩ × ⟨G⟩`. -/
theorem mem_solutionSet_swap {F G : Set D} {a a' b b' : D} {p : D × D} :
    p.swap ∈ solutionSet G F b b' a a' ↔ p ∈ solutionSet F G a a' b b' := by
  simp only [solutionSet, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, add_comm (b * _ * b')]
  tauto

/-- The length `n(f, g)` is symmetric under exchanging the roles of `F` and `G`. -/
theorem solutionLength_swap (F G : Set D) (p : D × D) :
    solutionLength G F p.swap = solutionLength F G p := by
  simp [solutionLength, add_comm]

/-- The block count `B(f, g)` is symmetric under exchanging the roles of `F` and `G`. -/
theorem solutionBlocks_swap (F G : Set D) (p : D × D) :
    solutionBlocks G F p.swap = solutionBlocks F G p := by
  simp [solutionBlocks, min_comm]

/-- The block-datum hypotheses are preserved by exchanging `(F, a, a')` with `(G, b, b')`. -/
theorem IsBlockDatum.swap {K : Type*} [Field K] [Algebra K D] {F G : Finset D} {a a' b b' : D}
    (h : IsBlockDatum K F G a a' b b') : IsBlockDatum K G F b b' a a' :=
  ⟨h.nonempty_right, h.nonempty_left, h.zero_notMem_right, h.zero_notMem_left, h.b_ne_zero,
    h.b'_ne_zero, h.a_ne_zero, h.a'_ne_zero, h.expanding_right, h.expanding_left⟩

end Swap

end BlockCountsUnitEquation

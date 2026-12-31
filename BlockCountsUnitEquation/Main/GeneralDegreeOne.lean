/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import BlockCountsUnitEquation.Reduction.Relation
public import BlockCountsUnitEquation.Heights.MinimalSum
public import BlockCountsUnitEquation.Main.Finiteness

/-!
# Ingredients for the case `d = 1` over a general centre

* In a commutative monoid every element of `⟨S⟩` has a block expression with at most `|S|` blocks
  (merge equal letters), so `B_S z ≤ |S|`.
* The height of a tuple is at most the sum of the heights of its entries.
* Products of powers of `S`-units are `S`-units.
* A central algebra of dimension one is commutative.
-/

@[expose] public section

namespace BlockCountsUnitEquation

open Module Height NumberField

section Commutative

variable {M : Type*} [CommMonoid M]

/-- In a commutative monoid, every element of `⟨S⟩` is `∏_{s ∈ S} s ^ e s`. -/
theorem exists_prod_pow_eq_of_mem_closure (S : Finset M) {z : M}
    (hz : z ∈ Subsemigroup.closure (S : Set M)) :
    ∃ e : M → ℕ, ∏ s ∈ S, s ^ e s = z := by
  classical
  induction hz using Subsemigroup.closure_induction with
  | mem x hx =>
    refine ⟨fun s ↦ if s = x then 1 else 0, ?_⟩
    rw [Finset.prod_eq_single_of_mem x (by simpa using hx)]
    · simp
    · intro s _ hs
      simp [hs]
  | mul x y _ _ hx hy =>
    obtain ⟨e₁, rfl⟩ := hx
    obtain ⟨e₂, rfl⟩ := hy
    exact ⟨e₁ + e₂, by simp [pow_add, Finset.prod_mul_distrib]⟩

/-- In a commutative monoid, every element of `⟨S⟩` has a block expression with at most `|S|`
blocks. -/
theorem exists_isBlockExpression_length_le_card (S : Finset M) {z : M}
    (hz : z ∈ Subsemigroup.closure (S : Set M)) :
    ∃ w, IsBlockExpression (S : Set M) z w ∧ w.length ≤ S.card := by
  classical
  obtain ⟨e, rfl⟩ := exists_prod_pow_eq_of_mem_closure S hz
  set T := S.filter fun s ↦ 0 < e s
  refine ⟨T.toList.map fun s ↦ (s, e s), ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    simp only [List.mem_map, Finset.mem_toList] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    exact ⟨by simpa using (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
  · rw [List.map_map]
    change (T.toList.map fun s ↦ s ^ e s).prod = _
    rw [Finset.prod_map_toList, Finset.prod_filter]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    split_ifs with h
    · rfl
    · simp [Nat.eq_zero_of_not_pos h]
  · simpa using Finset.card_filter_le S _

/-- In a commutative monoid, `B_S z ≤ |S|` for `z ∈ ⟨S⟩`. -/
theorem blockCount_le_card (S : Finset M) {z : M} (hz : z ∈ Subsemigroup.closure (S : Set M)) :
    blockCount (S : Set M) z ≤ S.card := by
  obtain ⟨w, hw, hlen⟩ := exists_isBlockExpression_length_le_card S hz
  exact (Nat.sInf_le (s := {r | ∃ w, IsBlockExpression (S : Set M) z w ∧ w.length = r})
    ⟨w, hw, rfl⟩).trans hlen

end Commutative

/-- If multiplication in a monoid is commutative, `B_S z ≤ |S|` for `z ∈ ⟨S⟩`. -/
theorem blockCount_le_card_of_mul_comm {M : Type*} [Monoid M] (hcomm : ∀ x y : M, x * y = y * x)
    (S : Finset M) {z : M} (hz : z ∈ Subsemigroup.closure (S : Set M)) :
    blockCount (S : Set M) z ≤ S.card :=
  letI : CommMonoid M := { (inferInstance : Monoid M) with mul_comm := hcomm }
  blockCount_le_card S hz

/-- The height of a tuple is at most the sum of the heights of its entries. -/
theorem logHeight_le_sum_logHeight₁_of_degreeOne {K : Type*} [Field K] [AdmissibleAbsValues K]
    {ι : Type*} [Fintype ι] (z : ι → K) : logHeight z ≤ ∑ i, logHeight₁ (z i) := by
  classical
  set x : ι → Fin 2 → K := fun a ↦ ![z a, 1]
  have hx : ∀ a, x a ≠ 0 := fun a h ↦ by simpa [x] using congrFun h 1
  set f : ι → ι → Fin 2 := fun i a ↦ if a = i then 0 else 1
  have hcomp : (fun I : ι → Fin 2 ↦ ∏ a, x a (I a)) ∘ f = z := by
    funext i
    simp only [Function.comp_apply, f, x]
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro a _ ha
      simp [ha]
  calc logHeight z = logHeight ((fun I : ι → Fin 2 ↦ ∏ a, x a (I a)) ∘ f) := by rw [hcomp]
    _ ≤ logHeight (fun I : ι → Fin 2 ↦ ∏ a, x a (I a)) := logHeight_comp_le _ _
    _ = ∑ a, logHeight (x a) := logHeight_fun_prod_eq hx
    _ = ∑ i, logHeight₁ (z i) := by simp [x, logHeight₁_eq_logHeight]

/-- A product of powers of `S`-units is an `S`-unit. -/
theorem isSUnit_prod_pow {k : Type*} [Field k] [NumberField k] {S : Finset (FinitePlace k)}
    {t : ℕ} {y : Fin t → k} (hy : ∀ ν, IsSUnit S (y ν)) (e : Fin t → ℕ) :
    IsSUnit S (∏ ν, y ν ^ e ν) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun ν _ ↦ pow_ne_zero _ (hy ν).1, fun v hv ↦ ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_one fun ν _ ↦ by rw [map_pow, (hy ν).2 v hv, one_pow]

/-- An algebra of dimension one over a field is commutative. -/
theorem mul_comm_of_finrank_eq_one {K D : Type*} [Field K] [Ring D] [Nontrivial D] [Algebra K D]
    (h1 : finrank K D = 1) (x y : D) : x * y = y * x := by
  have hsurj := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1).2
  obtain ⟨r, rfl⟩ := hsurj x
  obtain ⟨s, rfl⟩ := hsurj y
  rw [← map_mul, ← map_mul, mul_comm]

end BlockCountsUnitEquation

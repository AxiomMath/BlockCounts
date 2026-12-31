/-
Copyright (c) 2026 BlockCountsUnitEquation contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlockCountsUnitEquation contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Lattice coordinates modulo torsion

A finitely generated abelian group has elements `v₁, …, v_b` independent modulo torsion such that
every element is a torsion element times a monomial in the `vᵢ`.
-/

@[expose] public section

namespace BlockCountsUnitEquation

/-- A finitely generated abelian group has a free part: `v₁, …, v_b` independent modulo torsion
with every element a torsion element plus an integer combination of the `vᵢ`. -/
theorem exists_independent_add_isOfFinAddOrder {G : Type*} [AddCommGroup G] [AddGroup.FG G] :
    ∃ (b : ℕ) (v : Fin b → G),
      (∀ n : Fin b → ℤ, (∃ m : ℕ, 0 < m ∧ m • ∑ i, n i • v i = 0) → n = 0) ∧
      ∀ x : G, ∃ a : Fin b → ℤ, IsOfFinAddOrder (x - ∑ i, a i • v i) := by
  obtain ⟨b, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  refine ⟨b, fun i => f.symm (Finsupp.single i 1, 0), ?_, ?_⟩
  · have key : ∀ n : Fin b → ℤ, f (∑ i, n i • f.symm (Finsupp.single i 1, 0)) =
        (∑ i, n i • Finsupp.single i (1 : ℤ), 0) := by
      intro n
      simp [map_sum, map_zsmul, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    rintro n ⟨m, hm, h⟩
    funext j
    have h2 := congrArg (fun y => (f y).1 j) h
    simp only [map_nsmul, key, map_zero] at h2
    simp [Finsupp.single_apply] at h2
    simpa [hm.ne'] using h2
  · intro x
    refine ⟨fun i => (f x).1 i, ?_⟩
    have hx : x - ∑ i, (f x).1 i • f.symm (Finsupp.single i 1, 0) = f.symm (0, (f x).2) := by
      apply f.injective
      simp only [map_sub, map_sum, map_zsmul, AddEquiv.apply_symm_apply]
      ext j
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    rw [hx]
    exact f.symm.toAddMonoidHom.isOfFinAddOrder
      ((AddMonoidHom.inr (Fin b →₀ ℤ) _).isOfFinAddOrder (isOfFinAddOrder_of_finite (f x).2))

/-- Multiplicative form of `exists_independent_add_isOfFinAddOrder`: a finitely generated abelian
group has `v₁, …, v_b` independent modulo torsion with every `x` a torsion element times
`∏ vᵢ ^ aᵢ`. -/
theorem exists_independent_mul_isOfFinOrder {G : Type*} [CommGroup G] [Group.FG G] :
    ∃ (b : ℕ) (v : Fin b → G),
      (∀ n : Fin b → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ i, v i ^ n i) ^ m = 1) → n = 0) ∧
      ∀ x : G, ∃ a : Fin b → ℤ, IsOfFinOrder (x * (∏ i, v i ^ a i)⁻¹) := by
  obtain ⟨b, v, hv, hx⟩ := exists_independent_add_isOfFinAddOrder (G := Additive G)
  refine ⟨b, fun i => (v i).toMul, fun n ⟨m, hm, h⟩ => hv n ⟨m, hm, ?_⟩, fun x => ?_⟩
  · apply Additive.toMul.injective
    simpa [toMul_sum] using h
  · obtain ⟨a, ha⟩ := hx (Additive.ofMul x)
    refine ⟨a, ?_⟩
    rw [← isOfFinAddOrder_ofMul_iff]
    simpa [ofMul_prod, sub_eq_add_neg] using ha

/-- In a group without nontrivial `ℓ`-torsion (`ℓ` prime), every element of finite order is an
`ℓ`-th power. -/
theorem exists_pow_eq_of_isOfFinOrder {H : Type*} [Group H] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hroot : ∀ ζ : H, ζ ^ ℓ = 1 → ζ = 1) {x : H} (hx : IsOfFinOrder x) :
    ∃ y : H, y ^ ℓ = x := by
  have hcop : ℓ.Coprime (orderOf x) := by
    rw [Nat.Prime.coprime_iff_not_dvd hℓ]
    rintro ⟨d, hd⟩
    have hpos := hx.orderOf_pos
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hd; omega)
    have h1 : x ^ d = 1 := hroot _ (by rw [← pow_mul, mul_comm, ← hd, pow_orderOf_eq_one])
    have := orderOf_le_of_pow_eq_one hd0 h1
    have : d < orderOf x := by
      rw [hd]; exact lt_mul_left hd0 hℓ.one_lt
    omega
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  exact ⟨x ^ m, by rw [← pow_mul, mul_comm, pow_mul, hm]⟩

/-- **Descent modulo `ℓ`-th powers.** In an abelian group without nontrivial `ℓ`-torsion, if no
`∏ wᵢ ^ νᵢ` with `0 ≠ ν ∈ {0, …, ℓ − 1}^b` is an `ℓ`-th power, then `∏ wᵢ ^ aᵢ` has finite order
only for `a = 0`. -/
theorem eq_zero_of_isOfFinOrder_prod_zpow {H : Type*} [CommGroup H] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hroot : ∀ ζ : H, ζ ^ ℓ = 1 → ζ = 1) {b : ℕ} (w : Fin b → H)
    (hw : ∀ ν : Fin b → ℕ, (∀ i, ν i < ℓ) → ν ≠ 0 → ∀ y : H, y ^ ℓ ≠ ∏ i, w i ^ ν i)
    (a : Fin b → ℤ) (ha : IsOfFinOrder (∏ i, w i ^ a i)) : a = 0 := by
  induction hN : ∑ i, (a i).natAbs using Nat.strong_induction_on generalizing a with
  | _ N ih =>
  by_cases ha0 : a = 0
  · exact ha0
  have hℓ0 : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  set c : Fin b → ℤ := fun i => a i / ℓ with hc
  have hsplit : ∀ i, a i = (a i % ℓ).toNat + ℓ * c i := fun i => by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hℓ0.ne'), hc]
    rw [Int.emod_def]
    ring
  have hprod : ∏ i, w i ^ a i = (∏ i, w i ^ (a i % ℓ).toNat) * (∏ i, w i ^ c i) ^ ℓ := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    conv_lhs => rw [hsplit i]
    rw [zpow_add, zpow_natCast]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  by_cases hdvd : ∀ i, (ℓ : ℤ) ∣ a i
  · have hrem : ∀ i, (a i % ℓ).toNat = 0 := fun i => by
      simp [Int.emod_eq_zero_of_dvd (hdvd i)]
    have hac : ∀ i, a i = ℓ * c i := fun i => by simpa [hrem i] using hsplit i
    rw [hprod] at ha
    simp only [hrem, pow_zero, Finset.prod_const_one, one_mul] at ha
    have hc0 := ih (∑ i, (c i).natAbs) ?_ c ((isOfFinOrder_pow.mp ha).resolve_right
      hℓ.ne_zero) rfl
    · funext i; simp [hac i, hc0]
    · by_contra hge
      replace hge := not_lt.mp hge
      rw [← hN] at hge
      have hle : ∑ i, (a i).natAbs = ℓ * ∑ i, (c i).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hac i, Int.natAbs_mul, Int.natAbs_natCast]
      have hpos := hℓ.one_lt
      have hcz : ∑ i, (c i).natAbs = 0 := by nlinarith
      refine ha0 (funext fun i => ?_)
      have : (c i).natAbs = 0 := (Finset.sum_eq_zero_iff.mp hcz) i (Finset.mem_univ _)
      simp [hac i, Int.natAbs_eq_zero.mp this]
  · obtain ⟨j, hj⟩ := not_forall.mp hdvd
    exfalso
    obtain ⟨y, hy⟩ := exists_pow_eq_of_isOfFinOrder hℓ hroot ha
    refine hw (fun i => (a i % ℓ).toNat) (fun i => ?_) (fun h => ?_)
      (y * (∏ i, w i ^ c i)⁻¹) ?_
    · have := Int.emod_lt_of_pos (a i) hℓ0
      have := Int.emod_nonneg (a i) hℓ0.ne'
      omega
    · have h1 := congrFun h j
      simp only [Pi.zero_apply] at h1
      have h2 : a j % ℓ = 0 := by
        have := Int.emod_nonneg (a j) hℓ0.ne'
        omega
      exact hj (Int.dvd_of_emod_eq_zero h2)
    · rw [mul_pow, hy, hprod, inv_pow, mul_inv_cancel_right]

end BlockCountsUnitEquation

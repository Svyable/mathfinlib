/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Markets.Execution.CriticalTransactionCost

/-!
# The Nash equilibrium of the market impact game

Each of `m` traders has a position to trade by orders at the dates `t₀ < t₁ < ⋯`. Every order moves
the price for all of them, and the impact of an order `x` at a date `s` is `G (u - s) x` at a later
date `u`. Orders at the same date bear half of each other's impact, which is the expected cost when
they are executed in random order. An order `x` also costs `θ x²`. A trader knows the orders of the
others and looks for the cheapest way to trade the own position.

Schied and Zhang found the equilibrium. This module proves their theorem without risk aversion, for
deterministic orders and any number of traders: there is exactly one Nash equilibrium, and in it
trader `k`, with the position `X k`, sends the orders

`X̄ • v + (X k - X̄) • w`,

where `X̄` is the mean position and `v`, `w` are the vectors `equilibriumFractions G θ m t` and
`equilibriumFractions G θ 0 t`. So with equal positions all traders split them by `v`, and two
traders with opposite positions split them by `w`. The results on the signs of these fractions, in
`CriticalTransactionCost` and the modules after it, are results on the orders in equilibrium.

## Main definitions

* `gameCost`: the cost of a trader's orders, given the total orders of the others.
* `IsNashEquilibrium`: no trader can trade the own position at a lower cost.

## Main results

* `isMinOn_gameCost_iff`: the first-order condition for a best response.
* `isNashEquilibrium_iff`: existence, uniqueness and the form of the Nash equilibrium.
* `isNashEquilibrium_const_iff`, `isNashEquilibrium_opposite_iff`: equal and opposite positions.

## What is not proved

Risk aversion and strategies that react to the price are not treated. Schied and Zhang allow both;
without risk aversion their equilibrium is the deterministic one.

## References

* [Schied and Zhang, *A market impact game under transient price impact*][SchiedZhang2013]
* [Deep and Rachev, *The critical transaction cost in market impact games: a proof for convex decay
  kernels, and counterexamples*][DeepRachev2026]

## Tags

market impact game, Nash equilibrium, transient impact, transaction cost, optimal execution,
JEL G14, JEL C72, MSC 91A10, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.Propagator

open Finset Matrix FlatDecay

variable {n m : ℕ} {G : ℝ → ℝ} {θ c : ℝ} {t : Fin n → ℝ}

/-! ### Best responses -/

/-- The cost of the orders `y` of a trader while the others send the orders `z` in total: each order
pays the impact of all earlier orders, half the instantaneous impact of the orders of its date, and
the transaction cost. -/
noncomputable def gameCost (G : ℝ → ℝ) (θ : ℝ) (t z y : Fin n → ℝ) : ℝ :=
  ∑ i, y i * (impact G t (y + z) (t i) + G 0 * (y i + z i) / 2) + θ * ∑ i, y i ^ 2

theorem gameCost_eq (ht : StrictMono t) (z y : Fin n → ℝ) :
    gameCost G θ t z y = (pastPropagatorMatrix G t *ᵥ z) ⬝ᵥ y +
      (impactCost G t y + θ * ∑ i, y i ^ 2) := by
  have h1 (i : Fin n) : (pastPropagatorMatrix G t *ᵥ z) i =
      impact G t z (t i) + G 0 * z i / 2 := by
    have h2 : G 0 * z i / 2 = ∑ j, if j = i then G 0 * z j / 2 else 0 := by simp
    rw [h2]
    simp only [mulVec, dotProduct, pastPropagatorMatrix, Matrix.of_apply, impact]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j i with h | rfl | h
    · simp only [h.ne, h, ht h, ite_true, ite_false, add_zero, abs_of_pos (sub_pos.2 (ht h))]
    · simp only [lt_irrefl, ite_true, ite_false, zero_add]
      ring
    · simp only [h.ne', h.not_gt, (ht h).not_gt, ite_false, zero_mul, add_zero]
  have h3 (i : Fin n) : impact G t (y + z) (t i) = impact G t y (t i) + impact G t z (t i) := by
    simp only [impact, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [mul_add]
  rw [gameCost, impactCost, ← add_assoc, dotProduct, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [h1, h3]
  ring

/-- **Best responses.** Against the total orders `z` of the others, the orders `y` are the cheapest
with their total if and only if the marginal cost is the same at all dates. -/
theorem isMinOn_gameCost_iff (ht : StrictMono t) (hn : 0 < n) (hΓ : (propagatorMatrix G t).PosDef)
    (hθ : 0 ≤ θ) (z : Fin n → ℝ) {y : Fin n → ℝ} {V : ℝ} (hy : ∑ i, y i = V) :
    IsMinOn (gameCost G θ t z) {u | ∑ i, u i = V} y ↔
      ∃ ν : ℝ, pastPropagatorMatrix G t *ᵥ z + impactGameMatrix G θ 1 t *ᵥ y =
        ν • (1 : Fin n → ℝ) := by
  have hA := propagatorMatrix_add_memorylessKernel G θ ht.injective
  have hpos (u : Fin n → ℝ) (hu : u ≠ 0) : 0 < u ⬝ᵥ (impactGameMatrix G θ 1 t *ᵥ u) := by
    rw [impactGameMatrix_eq_weightedMatrix]
    exact sum_mul_weightedMatrix_mulVec_pos_of_quadForm_pos ((posDef_propagatorMatrix_iff G t).1 hΓ)
      (by norm_num) (by linarith) hu
  have hgap {u v : Fin n → ℝ} {ν : ℝ} (hv : pastPropagatorMatrix G t *ᵥ z +
      impactGameMatrix G θ 1 t *ᵥ v = ν • (1 : Fin n → ℝ)) (huv : ∑ i, u i = ∑ i, v i) :
      gameCost G θ t z u - gameCost G θ t z v =
        1 / 2 * ((u - v) ⬝ᵥ (impactGameMatrix G θ 1 t *ᵥ (u - v))) := by
    rw [gameCost_eq ht, gameCost_eq ht, ← impactCost_add_memorylessKernel G θ ht.injective u,
      ← impactCost_add_memorylessKernel G θ ht.injective v, ← hA]
    exact add_impactCost_sub_eq_quadratic_of_stationary ht.injective (by rw [hA]; exact hv) huv
  constructor
  · intro hmin
    obtain ⟨hdet, hsum⟩ := isUnit_det_impactGameMatrix (c := 1) hΓ hθ zero_le_one
    obtain ⟨w, hw⟩ : ∃ w, impactGameMatrix G θ 1 t *ᵥ w = 1 := ⟨_, mulVec_inv_one hdet⟩
    obtain ⟨r, hr⟩ : ∃ r, impactGameMatrix G θ 1 t *ᵥ r = pastPropagatorMatrix G t *ᵥ z :=
      ⟨(impactGameMatrix G θ 1 t)⁻¹ *ᵥ (pastPropagatorMatrix G t *ᵥ z), by
        rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [mulVec_zero] at hw
      exact zero_ne_one (congrFun hw ⟨0, hn⟩)
    have hS := hsum w hw0 hw
    obtain ⟨v, hv⟩ : ∃ v, v = ((V + ∑ i, r i) / ∑ i, w i) • w - r := ⟨_, rfl⟩
    have hv1 : pastPropagatorMatrix G t *ᵥ z + impactGameMatrix G θ 1 t *ᵥ v =
        ((V + ∑ i, r i) / ∑ i, w i) • (1 : Fin n → ℝ) := by
      rw [hv, mulVec_sub, mulVec_smul, hw, hr, add_sub_cancel]
    have hv2 : ∑ i, v i = V := by
      simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
      rw [div_mul_cancel₀ _ hS.ne', add_sub_cancel_right]
    have hyv : y = v := by
      by_contra hne
      have h1 := hpos _ (sub_ne_zero.2 hne)
      have h2 := isMinOn_iff.1 hmin v hv2
      linarith [hgap hv1 (hy.trans hv2.symm)]
    exact ⟨_, by rw [hyv]; exact hv1⟩
  · rintro ⟨ν, hν⟩
    refine isMinOn_iff.2 fun u hu ↦ ?_
    have h1 : 0 ≤ (u - y) ⬝ᵥ (impactGameMatrix G θ 1 t *ᵥ (u - y)) := by
      rcases eq_or_ne (u - y) 0 with h0 | h0
      · rw [h0, zero_dotProduct]
      · exact (hpos _ h0).le
    have h2 : ∑ i, u i = V := hu
    linarith [hgap hν (h2.trans hy.symm)]

/-! ### The equilibrium -/

/-- Nash equilibrium of the traders with the positions `X`: each of them trades the own position,
and no other orders that do so are cheaper while the others keep to theirs. -/
def IsNashEquilibrium (G : ℝ → ℝ) (θ : ℝ) (t : Fin n → ℝ) (X : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) : Prop :=
  ∀ k, ∑ i, x k i = X k ∧
    IsMinOn (gameCost G θ t (∑ l ∈ univ.erase k, x l)) {y | ∑ i, y i = X k} (x k)

theorem eq_smul_equilibriumFractions (hΓ : (propagatorMatrix G t).PosDef) (hθ : 0 ≤ θ) (hc : 0 ≤ c)
    {y : Fin n → ℝ} {ν : ℝ} (hy : impactGameMatrix G θ c t *ᵥ y = ν • (1 : Fin n → ℝ)) :
    y = (∑ i, y i) • equilibriumFractions G θ c t := by
  obtain ⟨hdet, hsum⟩ := isUnit_det_impactGameMatrix hΓ hθ hc
  obtain ⟨w, hw⟩ : ∃ w, w = (impactGameMatrix G θ c t)⁻¹ *ᵥ (1 : Fin n → ℝ) := ⟨_, rfl⟩
  have h1 : y = ν • w := by
    rw [hw, ← mulVec_smul, ← hy, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  rcases eq_or_ne w 0 with h0 | h0
  · simp [h1, h0]
  have hS := hsum w h0 (hw ▸ mulVec_inv_one hdet)
  have h2 : ∑ i, y i = ν * ∑ i, w i := by simp [h1, mul_sum]
  funext i
  rw [h2, Pi.smul_apply, equilibriumFractions, ← hw, h1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem impactGameMatrix_mulVec_equilibriumFractions (hn : 0 < n)
    (hΓ : (propagatorMatrix G t).PosDef) (hθ : 0 ≤ θ) (hc : 0 ≤ c) :
    (∃ ν : ℝ, impactGameMatrix G θ c t *ᵥ equilibriumFractions G θ c t = ν • (1 : Fin n → ℝ)) ∧
      ∑ i, equilibriumFractions G θ c t i = 1 := by
  obtain ⟨hdet, hsum⟩ := isUnit_det_impactGameMatrix hΓ hθ hc
  have h1 := mulVec_inv_one hdet
  have h2 : (impactGameMatrix G θ c t)⁻¹ *ᵥ (1 : Fin n → ℝ) ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at h1
    exact zero_ne_one (congrFun h1 ⟨0, hn⟩)
  have hS := hsum _ h2 h1
  have h3 : equilibriumFractions G θ c t = (∑ j, ((impactGameMatrix G θ c t)⁻¹ *ᵥ 1) j)⁻¹ •
      ((impactGameMatrix G θ c t)⁻¹ *ᵥ 1) := by
    funext i
    rw [equilibriumFractions, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  refine ⟨⟨_, by rw [h3, mulVec_smul, h1]⟩, ?_⟩
  simp only [equilibriumFractions, ← sum_div]
  exact div_self hS.ne'

theorem impactGameMatrix_mulVec (c : ℝ) (v : Fin n → ℝ) : impactGameMatrix G θ c t *ᵥ v =
    impactGameMatrix G θ 0 t *ᵥ v + c • (pastPropagatorMatrix G t *ᵥ v) := by
  have h1 : impactGameMatrix G θ c t =
      impactGameMatrix G θ 0 t + c • pastPropagatorMatrix G t := by
    simp only [impactGameMatrix]
    module
  rw [h1, add_mulVec, smul_mulVec]

/-- **The Nash equilibrium of the market impact game** (Schied and Zhang). With `X̄` the mean
position, there is exactly one equilibrium: trader `k` trades `X̄` in the fractions for `m` equal
positions and the rest `X k - X̄` in the fractions for positions of total zero. -/
theorem isNashEquilibrium_iff (ht : StrictMono t) (hn : 0 < n) (hΓ : (propagatorMatrix G t).PosDef)
    (hθ : 0 ≤ θ) {X : Fin m → ℝ} {x : Fin m → Fin n → ℝ} :
    IsNashEquilibrium G θ t X x ↔ ∀ k, x k =
      ((∑ l, X l) / m) • equilibriumFractions G θ m t +
        (X k - (∑ l, X l) / m) • equilibriumFractions G θ 0 t := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ l, x l := ⟨_, rfl⟩
  have hBR (k : Fin m) (hk : ∑ i, x k i = X k) :
      IsMinOn (gameCost G θ t (∑ l ∈ univ.erase k, x l)) {y | ∑ i, y i = X k} (x k) ↔
        ∃ ν : ℝ, impactGameMatrix G θ 0 t *ᵥ x k + pastPropagatorMatrix G t *ᵥ S =
          ν • (1 : Fin n → ℝ) := by
    rw [isMinOn_gameCost_iff ht hn hΓ hθ _ hk, sum_erase_eq_sub (mem_univ k), ← hS,
      impactGameMatrix_mulVec 1, mulVec_sub, one_smul]
    refine exists_congr fun ν ↦ ?_
    rw [add_comm (impactGameMatrix G θ 0 t *ᵥ x k) (pastPropagatorMatrix G t *ᵥ x k), ← add_assoc,
      sub_add_cancel, add_comm]
  constructor
  · intro h k
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
    choose ν hν using fun l ↦ (hBR l (h l).1).1 (h l).2
    have hsum : impactGameMatrix G θ 0 t *ᵥ S + (m : ℝ) • (pastPropagatorMatrix G t *ᵥ S) =
        (∑ l, ν l) • (1 : Fin n → ℝ) := by
      rw [sum_smul, ← sum_congr rfl fun l _ ↦ hν l, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, Nat.cast_smul_eq_nsmul]
      congr 1
      rw [hS, mulVec_sum]
    have hSX : ∑ i, S i = ∑ l, X l := by
      simp only [hS, Finset.sum_apply]
      rw [sum_comm]
      exact sum_congr rfl fun l _ ↦ (h l).1
    have hSf : S = (∑ l, X l) • equilibriumFractions G θ m t := by
      rw [← hSX]
      exact eq_smul_equilibriumFractions hΓ hθ m.cast_nonneg
        ((impactGameMatrix_mulVec _ _).trans hsum)
    have hdiff : impactGameMatrix G θ 0 t *ᵥ (x k - (1 / m : ℝ) • S) =
        (ν k - (∑ l, ν l) / m) • (1 : Fin n → ℝ) := by
      rw [mulVec_sub, mulVec_smul]
      funext i
      have e1 := congrFun (hν k) i
      have e2 := congrFun hsum i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at e1 e2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
      rw [← e1, ← e2]
      field_simp
      ring
    have h3 := eq_smul_equilibriumFractions hΓ hθ le_rfl hdiff
    have h4 : ∑ i, (x k - (1 / m : ℝ) • S) i = X k - (∑ l, X l) / m := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, hSX, (h k).1]
      ring
    rw [h4, hSf, sub_eq_iff_eq_add, smul_smul, one_div_mul_eq_div] at h3
    rw [h3, add_comm]
  · intro h k
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
    obtain ⟨⟨ν₁, h1⟩, s1⟩ :=
      impactGameMatrix_mulVec_equilibriumFractions hn hΓ hθ (m.cast_nonneg (α := ℝ))
    obtain ⟨⟨ν₀, h0⟩, s0⟩ := impactGameMatrix_mulVec_equilibriumFractions hn hΓ hθ le_rfl
    have hk : ∑ i, x k i = X k := by
      simp only [h k, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, s1, s0]
      ring
    have hSf : S = (∑ l, X l) • equilibriumFractions G θ m t := by
      rw [hS, sum_congr rfl fun l _ ↦ h l, sum_add_distrib, ← sum_smul, ← sum_smul, sum_sub_distrib,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hm, sub_self,
        zero_smul, add_zero]
    refine ⟨hk, (hBR k hk).2 ⟨(∑ l, X l) / m * ν₁ + (X k - (∑ l, X l) / m) * ν₀, ?_⟩⟩
    rw [impactGameMatrix_mulVec] at h1
    rw [h k, hSf, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, h0]
    funext i
    have e1 := congrFun h1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at e1 ⊢
    rw [← e1]
    field_simp
    ring

/-- Traders with equal positions all split them by the fractions for their number. -/
theorem isNashEquilibrium_const_iff (ht : StrictMono t) (hn : 0 < n)
    (hΓ : (propagatorMatrix G t).PosDef) (hθ : 0 ≤ θ) {V : ℝ} {x : Fin m → Fin n → ℝ} :
    IsNashEquilibrium G θ t (fun _ ↦ V) x ↔ ∀ k, x k = V • equilibriumFractions G θ m t := by
  rw [isNashEquilibrium_iff ht hn hΓ hθ]
  refine forall_congr' fun k ↦ ?_
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hm, sub_self,
    zero_smul, add_zero]

/-- Two traders with opposite positions split them by the fractions for total zero. -/
theorem isNashEquilibrium_opposite_iff (ht : StrictMono t) (hn : 0 < n)
    (hΓ : (propagatorMatrix G t).PosDef) (hθ : 0 ≤ θ) {V : ℝ} {x : Fin 2 → Fin n → ℝ} :
    IsNashEquilibrium G θ t ![V, -V] x ↔
      x 0 = V • equilibriumFractions G θ 0 t ∧ x 1 = -V • equilibriumFractions G θ 0 t := by
  rw [isNashEquilibrium_iff ht hn hΓ hθ, Fin.forall_fin_two]
  simp

end MathFinLib.Propagator

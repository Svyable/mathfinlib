/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Markets.Execution.PropagatorNoManipulation

/-!
# Fixed-volume execution with transient impact and a price trend

A signed order at date `i` pays the quoted unaffected price per unit and the existing
transient impact cost. A deterministic vector of unaffected prices contributes one linear
term to the objective, and feasibility fixes the total signed volume.

At a feasible schedule whose marginal costs agree across dates, the exact cost increase
for every feasible change in orders is half the propagator quadratic form on that change.
On a nonempty grid, a positive definite propagator has a unique minimizer at every target
volume. The schedule is constructed by solving against the vector of ones and the unaffected
prices. Orders may have either sign.

## Main results

* `add_impactCost_sub_eq_quadratic_of_stationary` gives the exact cost gap when
  marginal execution costs agree across dates.
* `existsUnique_isMinOn_add_impactCost` gives existence and uniqueness for a nonempty grid
  of distinct dates and a positive definite propagator matrix.

## References

* [Gatheral, *No-dynamic-arbitrage and market impact*][Gatheral2010], §2
* [Boyd and Vandenberghe, *Convex Optimization*][BoydVandenberghe2004], §10.1.1

## Tags

optimal execution, transient impact, deterministic prices, affine constraint, JEL G14, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.Propagator

open Matrix Finset

variable {n : ℕ} {t : Fin n → ℝ} {G : ℝ → ℝ}

/-- A schedule with the same total volume as a stationary schedule pays an exact
quadratic cost for the change in orders. The common marginal cost cancels. -/
theorem add_impactCost_sub_eq_quadratic_of_stationary (ht : Function.Injective t)
    {c x y : Fin n → ℝ} {ν : ℝ}
    (hstat : c + propagatorMatrix G t *ᵥ x = ν • (1 : Fin n → ℝ))
    (hvolume : (∑ i, y i) = ∑ i, x i) :
    (c ⬝ᵥ y + impactCost G t y) - (c ⬝ᵥ x + impactCost G t x) =
      (1 / 2) * ((y - x) ⬝ᵥ (propagatorMatrix G t *ᵥ (y - x))) := by
  let Γ := propagatorMatrix G t
  let d := y - x
  have he : y = x + d := by dsimp [d]; abel
  have hsymm : Γ.IsSymm := isHermitian_iff_isSymm.mp (propagatorMatrix_isHermitian G t)
  have hsum : d ⬝ᵥ (1 : Fin n → ℝ) = 0 := by
    simp only [dotProduct_one, d, Pi.sub_apply, sum_sub_distrib, hvolume, sub_self]
  have hlinear : c ⬝ᵥ d + d ⬝ᵥ (Γ *ᵥ x) = 0 := by
    rw [dotProduct_comm c d, ← dotProduct_add]
    change d ⬝ᵥ (c + propagatorMatrix G t *ᵥ x) = 0
    rw [hstat, dotProduct_smul, hsum, smul_zero]
  have hquad : y ⬝ᵥ (Γ *ᵥ y) =
      x ⬝ᵥ (Γ *ᵥ x) + 2 * (d ⬝ᵥ (Γ *ᵥ x)) + d ⬝ᵥ (Γ *ᵥ d) := by
    rw [he]
    simp only [mulVec_add, dotProduct_add, add_dotProduct,
      hsymm.dotProduct_mulVec_comm (x := x) (y := d)]
    ring
  have hc : c ⬝ᵥ y = c ⬝ᵥ x + c ⬝ᵥ d := by rw [he, dotProduct_add]
  rw [impactCost_eq_half_quadForm G ht y, impactCost_eq_half_quadForm G ht x]
  change (c ⬝ᵥ y + 1 / 2 * (y ⬝ᵥ (Γ *ᵥ y))) - (c ⬝ᵥ x + 1 / 2 * (x ⬝ᵥ (Γ *ᵥ x))) =
    1 / 2 * (d ⬝ᵥ (Γ *ᵥ d))
  rw [hquad, hc]
  linear_combination hlinear

/-- With at least one trading date and a positive definite propagator matrix, there
is exactly one optimal signed order vector at every prescribed volume and every
deterministic vector of unaffected prices. -/
theorem existsUnique_isMinOn_add_impactCost (hn : 0 < n) (ht : Function.Injective t)
    (hΓ : (propagatorMatrix G t).PosDef) (c : Fin n → ℝ) (volume : ℝ) :
    ∃! x : Fin n → ℝ, (∑ i, x i) = volume ∧
      IsMinOn (fun y ↦ c ⬝ᵥ y + impactCost G t y) {y | (∑ i, y i) = volume} x := by
  let Γ := propagatorMatrix G t
  have hpd : Γ.PosDef := hΓ
  have hnormal : (1 : Fin n → ℝ) ≠ 0 := fun h ↦
    one_ne_zero (congrFun h ⟨0, hn⟩)
  let p := Γ⁻¹ *ᵥ (1 : Fin n → ℝ)
  let q := Γ⁻¹ *ᵥ c
  have hinv (v : Fin n → ℝ) : Γ *ᵥ (Γ⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv Γ (Γ.isUnit_iff_isUnit_det.mp hpd.isUnit), one_mulVec]
  have hpos : 0 < ∑ i, p i := by
    rw [← one_dotProduct]
    simpa only [p, star_trivial] using hpd.inv.dotProduct_mulVec_pos hnormal
  let ν := (volume + ∑ i, q i) / (∑ i, p i)
  let x := ν • p - q
  have hx : (∑ i, x i) = volume := by
    change (∑ i, (ν * p i - q i)) = volume
    rw [sum_sub_distrib, ← mul_sum,
      show ν * (∑ i, p i) = volume + ∑ i, q i from div_mul_cancel₀ _ hpos.ne']
    exact add_sub_cancel_right volume _
  have hstat : c + Γ *ᵥ x = ν • (1 : Fin n → ℝ) := by
    change c + Γ *ᵥ (ν • p - q) = _
    rw [mulVec_sub, mulVec_smul, hinv (1 : Fin n → ℝ), hinv c]
    abel
  have gap {y : Fin n → ℝ} (hy : (∑ i, y i) = volume) :
      (c ⬝ᵥ y + impactCost G t y) - (c ⬝ᵥ x + impactCost G t x) =
        (1 / 2) * ((y - x) ⬝ᵥ (Γ *ᵥ (y - x))) :=
    add_impactCost_sub_eq_quadratic_of_stationary ht hstat (hy.trans hx.symm)
  refine ⟨x, ⟨hx, isMinOn_iff.2 fun y hy ↦ sub_nonneg.mp ?_⟩, fun y hy ↦ ?_⟩
  · rw [gap hy]
    exact mul_nonneg (by norm_num) (by simpa only [star_trivial] using
      hpd.posSemidef.dotProduct_mulVec_nonneg (y - x))
  · by_contra hne
    have hquad : 0 < (y - x) ⬝ᵥ (Γ *ᵥ (y - x)) := by
      simpa only [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    have hgap : 0 < (c ⬝ᵥ y + impactCost G t y) - (c ⬝ᵥ x + impactCost G t x) := by
      rw [gap hy.1]
      exact mul_pos (by norm_num) hquad
    exact (not_lt_of_ge (isMinOn_iff.1 hy.2 x hx)) (sub_pos.mp hgap)

end MathFinLib.Propagator

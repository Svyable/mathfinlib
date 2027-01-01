/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib

/-!
# Two sellers, three dates, and a purchase in between

Two traders each sell 907961 shares of the same stock at the dates `0`, `1/7` and `1`. The price
impact of an order decays like `1 / (1 + s²)`, which is flat right after the order, and every order
`x` also costs `x² / 4`. For a convex kernel with the same initial impact this cost is enough to
keep all equilibrium orders on the selling side (Deep and Rachev). Here it is not: each trader sells
547935 shares, buys back 5950 and sells 365976 (`orders_of_each_seller`).

A higher cost repairs this grid but not all grids. With Gaussian decay there is, for every cost, a
set of dates at which one of the two sellers' orders is a purchase (`no_cost_is_enough`). The game
and its equilibrium vectors are those of Schied and Zhang; the kernel is an assumption, not an
estimate.

## Main definitions

* `smoothDecay`: the decay kernel `1 / (1 + s²)`.

## Main results

* `two_seller_fractions`: the equilibrium fractions at the dates `0, 1/7, 1`.
* `orders_of_each_seller`: the three orders for 907961 shares.
* `no_cost_is_enough`: with Gaussian decay no quadratic cost excludes purchases on all grids.

## References

* [Deep and Rachev, *The critical transaction cost in market impact games: a proof for convex decay
  kernels, and counterexamples*][DeepRachev2026], Theorem 2.1 and Question 4.3
* [Schied and Zhang, *A market impact game under transient price impact*][SchiedZhang2013]

## Tags

market impact game, transient impact, transaction cost, JEL G14, JEL C72, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.Examples.TwoSellers

open Finset Matrix MathFinLib.Propagator MathFinLib.FlatDecay

/-- Price impact that starts at one, flat, and decays like the inverse square of the time. -/
noncomputable def smoothDecay (s : ℝ) : ℝ := 1 / (1 + s ^ 2)

private theorem gameMatrix_eq : impactGameMatrix smoothDecay (1 / 4) 2 ![0, 1 / 7, 1] =
    !![2, 49 / 50, 1 / 2; 49 / 25, 2, 49 / 85; 1, 98 / 85, 2] := by
  rw [impactGameMatrix_eq_weightedMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [weightedMatrix, smoothDecay]

/-- The equilibrium fractions of two traders with equal positions at the dates `0, 1/7, 1`. -/
theorem two_seller_fractions : equilibriumFractions smoothDecay (1 / 4) 2 ![0, 1 / 7, 1] =
    ![547935 / 907961, -5950 / 907961, 365976 / 907961] := by
  refine equilibriumFractions_eq_of_mulVec (k := 1273027 / 907961) ?_ ?_ ?_
  · rw [gameMatrix_eq, det_fin_three, isUnit_iff_ne_zero]
    norm_num
  · rw [gameMatrix_eq]
    ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]

/-- Each of the two traders sells, buys and sells again. -/
theorem orders_of_each_seller (i : Fin 3) :
    907961 * equilibriumFractions smoothDecay (1 / 4) 2 ![0, 1 / 7, 1] i =
      (![547935, -5950, 365976] : Fin 3 → ℝ) i := by
  rw [two_seller_fractions]
  fin_cases i <;> norm_num

/-- **No cost is enough under Gaussian decay.** Whatever the quadratic cost `θ`, some dates make one
equilibrium order of two sellers with equal positions a purchase. -/
theorem no_cost_is_enough {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ (n : ℕ) (t : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧
      ∃ i, equilibriumFractions (fun s ↦ Real.exp (-ρ * s ^ 2)) θ 2 t i < 0 :=
  exists_equilibriumFractions_gaussian_neg hρ two_pos hθ

end MathFinLib.Examples.TwoSellers

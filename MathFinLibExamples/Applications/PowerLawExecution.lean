/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib

/-!
# Buying eight units when impact decays like a power of time

Measured price impact is often fitted with a power law, here `(1 + s) ^ (-γ)` with `γ > 0`. The
kernel is strictly convex and decreasing, so whatever the exponent and the dates, a desk that
buys at least cost buys at every date (`powerLaw_orders_pos`): an execution algorithm may be
barred from selling during a purchase at no extra cost.

For `γ = 1` and the dates `0, 1, 2` the fractions are `3/8, 1/4, 3/8`. Eight units are bought as
`3, 2, 3` (`eight_units_unique`), which saves `4/27` in impact cost against equal orders
(`equal_split_premium`). The comparison is deterministic and discrete. It includes no price trend
and no inventory risk, and the kernel is an assumption, not an estimate.

## Main definitions

* `powerLaw`: the decay kernel `(1 + s) ^ (-γ)`.

## Main results

* `powerLaw_orders_pos`: a least-cost purchase program buys at every date.
* `powerLaw_noPriceManipulation`: power-law decay admits no price manipulation.
* `eight_units_unique`: the unique least-cost program for eight units.
* `equal_split_premium`: the extra cost of equal orders.

## References

* [Gatheral, *No-dynamic-arbitrage and market impact*][Gatheral2010], §2
* [Alfonsi, Schied and Slynko, *Order book resilience, price manipulation, and the positive
  portfolio problem*][AlfonsiSchiedSlynko2012], §2

## Tags

optimal execution, transient impact, power-law decay, JEL G14, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.Examples.PowerLawExecution

open Finset Matrix MathFinLib.Propagator

/-- Price impact that starts at one and decays like a power of the elapsed time. -/
noncomputable def powerLaw (γ s : ℝ) : ℝ := (1 + s) ^ (-γ)

theorem strictConvexOn_powerLaw {γ : ℝ} (hγ : 0 < γ) :
    StrictConvexOn ℝ (Set.Ici 0) (powerLaw γ) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx1 : 0 < 1 + x := by linarith [Set.mem_Ici.1 hx]
  have hy1 : 0 < 1 + y := by linarith [Set.mem_Ici.1 hy]
  have hmix : 1 + (a • x + b • y) = a • (1 + x) + b • (1 + y) := by
    simp only [smul_eq_mul]
    linear_combination (-1 : ℝ) * hab
  have hlog := strictConcaveOn_log_Ioi.2 hx1 hy1 (fun h ↦ hxy (add_left_cancel h)) ha hb hab
  have hmix1 : 0 < a • (1 + x) + b • (1 + y) := by
    simp only [smul_eq_mul]
    positivity
  simp only [powerLaw, hmix, Real.rpow_def_of_pos hx1, Real.rpow_def_of_pos hy1,
    Real.rpow_def_of_pos hmix1]
  calc Real.exp (Real.log (a • (1 + x) + b • (1 + y)) * -γ)
      < Real.exp (a • (Real.log (1 + x) * -γ) + b • (Real.log (1 + y) * -γ)) := by
        refine Real.exp_lt_exp.2 ?_
        simp only [smul_eq_mul] at hlog ⊢
        nlinarith
    _ ≤ a • Real.exp (Real.log (1 + x) * -γ) + b • Real.exp (Real.log (1 + y) * -γ) :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab

theorem antitoneOn_powerLaw {γ : ℝ} (hγ : 0 < γ) : AntitoneOn (powerLaw γ) (Set.Ici 0) :=
  fun x hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.1 hx])
    (by linarith) (by linarith)

/-- Power-law decay admits no price manipulation. -/
theorem powerLaw_noPriceManipulation {γ : ℝ} (hγ : 0 < γ) : NoPriceManipulation (powerLaw γ) :=
  noPriceManipulation_of_convexOn (strictConvexOn_powerLaw hγ).convexOn (antitoneOn_powerLaw hγ)
    fun d hd ↦ Real.rpow_nonneg (by linarith) _

/-- **A least-cost purchase program buys at every date**, for every power-law exponent and every
set of distinct dates. Sales were allowed in the comparison. -/
theorem powerLaw_orders_pos {γ : ℝ} (hγ : 0 < γ) {n : ℕ} [NeZero n] {t : Fin n → ℝ}
    (ht : Function.Injective t) {V : ℝ} (hV : 0 < V) {x : Fin n → ℝ} (hx : ∑ i, x i = V)
    (hmin : IsMinOn (impactCost (powerLaw γ) t) {z | ∑ i, z i = V} x) (i : Fin n) : 0 < x i := by
  obtain ⟨y, hy, -, h⟩ := exists_pos_fractions_isMinOn_impactCost_iff
    (strictConvexOn_powerLaw hγ) (antitoneOn_powerLaw hγ) ht
  rw [(h V x).1 ⟨hx, hmin⟩]
  exact mul_pos hV (hy i)

private theorem powerLaw_one_zero : powerLaw 1 0 = 1 := by simp [powerLaw]

private theorem powerLaw_one_one : powerLaw 1 1 = 1 / 2 := by
  norm_num [powerLaw, Real.rpow_neg_one]

private theorem powerLaw_one_two : powerLaw 1 2 = 1 / 3 := by
  norm_num [powerLaw, Real.rpow_neg_one]

private theorem dates_injective : Function.Injective (![0, 1, 2] : Fin 3 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij

/-- Among signed schedules for eight units at the dates `0, 1, 2`, the only one of least impact
cost under the kernel `1 / (1 + s)` buys three, two and three. -/
theorem eight_units_unique (x : Fin 3 → ℝ) :
    (∑ i, x i = 8 ∧ IsMinOn (impactCost (powerLaw 1) ![0, 1, 2]) {z | ∑ i, z i = 8} x) ↔
      x = ![3, 2, 3] := by
  have hpos (z : Fin 3 → ℝ) (_ : ∑ i, z i = 0) (hz : z ≠ 0) :
      0 < impactCost (powerLaw 1) ![0, 1, 2 * 1] z := by
    rw [mul_one, impactCost_eq_half_quadForm _ dates_injective]
    have := (posDef_propagatorMatrix_of_convexOn (strictConvexOn_powerLaw one_pos).convexOn
      (antitoneOn_powerLaw one_pos) (fun d hd ↦ Real.rpow_nonneg (by linarith) _)
      ⟨1, zero_le_one, by norm_num [powerLaw_one_zero, powerLaw_one_one]⟩
      dates_injective).dotProduct_mulVec_pos hz
    rw [star_trivial] at this
    linarith
  have h := isMinOn_impactCost_three_dates_iff one_pos hpos 8 x
  rw [mul_one, powerLaw_one_zero, powerLaw_one_one, powerLaw_one_two] at h
  rw [h]
  have hschedule : ((8 : ℝ) / (3 * 1 + 1 / 3 - 4 * (1 / 2))) •
      (![1 - 1 / 2, 1 + 1 / 3 - 2 * (1 / 2), 1 - 1 / 2] : Fin 3 → ℝ) = ![3, 2, 3] := by
    ext i
    fin_cases i <;> norm_num
  rw [hschedule]

/-- Three equal orders for the same eight units pay `4/27` more in impact cost. -/
theorem equal_split_premium :
    impactCost (powerLaw 1) ![0, 1, 2] ![8 / 3, 8 / 3, 8 / 3] -
      impactCost (powerLaw 1) ![0, 1, 2] ![3, 2, 3] = 4 / 27 := by
  rw [impactCost_eq_half_quadForm _ dates_injective, impactCost_eq_half_quadForm _ dates_injective,
    quadForm_propagatorMatrix, quadForm_propagatorMatrix]
  norm_num [Fin.sum_univ_three, powerLaw_one_zero, powerLaw_one_one, powerLaw_one_two]

end MathFinLib.Examples.PowerLawExecution

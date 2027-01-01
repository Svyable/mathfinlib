/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Markets.Execution.PropagatorOptimalExecution
public import MathFinLib.Probability.Analysis.FlatDecayKernel

/-!
# A kernel flat at zero has no critical transaction cost

Traders send orders at the dates `t₀ < t₁ < ⋯` and move the price by an impact that decays with the
kernel `G`. An order `x` costs a further `θ x²`. Without risk aversion the equilibrium orders are
built from the solution of `A x = 1`, where the matrix `A` weights the impact of the earlier orders
by a number `c` (`impactGameMatrix`): `c` traders with equal positions have the weight `c`,
positions of total zero the weight `0`, and a single trader is the case `c = 1`. An entry of the
other sign is an order against the direction of the trade.

For convex kernels a cost of `|c - 1| / 4 · G 0` is enough to exclude such orders on every grid of
dates (Deep and Rachev). Suppose instead that the kernel is strictly positive definite and
nonincreasing, not constant, and flat at zero, `G'(0+) = 0`, like the Gaussian kernel. Then no cost
is enough: for every `c > 0` and every `θ ≥ 0` some grid leaves an order of the wrong sign
(`exists_equilibriumFractions_neg`). For two traders this answers Question 4.3 of Deep and Rachev.
The title of a note by Zixuan He (Zenodo 25131375, December 2026) announces a result of this kind
for two traders; the archive no longer holds the note and its text was not seen here.
For `c = 1` it concerns one trader, whose cheapest schedule under impact and the cost `θ x²`
still both buys and sells (`isMinOn_impactCost_add_iff`).

The proof has two steps. Orders at `m` dates close together act on the rest of the grid like
one order with a smaller diagonal entry, which decreases to the critical one as `m` grows
(`weightedMatrix_cluster_mulVec`). So a wrong sign on any grid at the critical cost gives one at
every larger cost (`HasNegativeEntry.of_le`, `equilibriumFractions_nonneg_critical`). At the
critical cost three dates suffice, if the kernel falls much more slowly over the first gap than over
the second (`hasNegativeEntry_three_dates`), and a flat kernel has such gaps
(`exists_faster_decay`).

## Main definitions

* `impactGameMatrix`, `equilibriumFractions`: the market impact game without risk aversion.

## Main results

* `exists_equilibriumFractions_neg`: no transaction cost removes the orders of the wrong sign.
* `equilibriumFractions_nonneg_critical`: a cost that removes them on all grids can be lowered to
  `|c - 1| / 4 · G 0`.
* `isMinOn_impactCost_add_iff`: for `c = 1` the fractions are the unique cheapest schedule.
* `exists_equilibriumFractions_gaussian_neg`: the Gaussian kernel.

## What is not proved

The grids found here have dates close together; all fine grids, evenly spaced ones included, are
treated in `CriticalTransactionCostFineGrid`. That the fractions are the orders in the Nash
equilibrium is proved in `MarketImpactGame`. Traders are not risk averse. For `c = 0` only
`equilibriumFractions_nonneg_critical` applies. Which kernels admit a critical cost at all is open;
`CriticalTransactionCostNonconvex` has kernels that are not convex and do.

## References

* [Deep and Rachev, *The critical transaction cost in market impact games: a proof for convex decay
  kernels, and counterexamples*][DeepRachev2026], Theorem 2.1 and Question 4.3
* [Schied and Zhang, *A market impact game under transient price impact*][SchiedZhang2013]
* [Alfonsi, Schied and Slynko, *Order book resilience, price manipulation, and the positive
  portfolio problem*][AlfonsiSchiedSlynko2012], §2

## Tags

price impact, market impact game, transaction cost, transaction-triggered price manipulation,
optimal execution, JEL G14, JEL C72, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.Propagator

open Finset Matrix FlatDecay

variable {n : ℕ} {G : ℝ → ℝ} {θ c : ℝ}

/-! ### Positive definite propagator matrices -/

theorem posDef_propagatorMatrix_iff (G : ℝ → ℝ) (t : Fin n → ℝ) : (propagatorMatrix G t).PosDef ↔
    ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * x j * G |t i - t j| := by
  rw [posDef_iff_dotProduct_mulVec, and_iff_right (propagatorMatrix_isHermitian G t)]
  simp only [star_trivial, quadForm_propagatorMatrix]

/-- The kernel is positive definite when its propagator matrices at distinct dates are. -/
theorem posDefKernel_iff_posDef (G : ℝ → ℝ) : PosDefKernel G ↔
    ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef := by
  simp only [PosDefKernel, posDef_propagatorMatrix_iff]

/-- A kernel with positive definite propagator matrices admits no price manipulation. -/
theorem noPriceManipulation_of_posDef
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef) :
    NoPriceManipulation G :=
  (noPriceManipulation_iff_posSemidef G).2 fun n t ht ↦ (hΓ n t ht).posSemidef

/-! ### The market impact game -/

/-- The part of the propagator matrix due to earlier trades, with half the instantaneous impact on
the diagonal. -/
noncomputable def pastPropagatorMatrix (G : ℝ → ℝ) (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = i then G 0 / 2 else if j < i then G |t i - t j| else 0

/-- The matrix of the equilibrium equations of the market impact game without risk aversion, at the
quadratic transaction cost `θ`. With `c` traders of equal positions the weight is `c`; for
positions of total zero it is `0`; a single trader is the case `c = 1`. -/
noncomputable def impactGameMatrix (G : ℝ → ℝ) (θ c : ℝ) (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  propagatorMatrix G t + (2 * θ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    (c - 1) • pastPropagatorMatrix G t

/-- The fractions in which the traders of the impact game place their orders in equilibrium: the
solution of `A x = 1`, for the matrix `A` of the game, scaled to total one. -/
noncomputable def equilibriumFractions (G : ℝ → ℝ) (θ c : ℝ) (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((impactGameMatrix G θ c t)⁻¹ *ᵥ 1) i / ∑ j, ((impactGameMatrix G θ c t)⁻¹ *ᵥ 1) j

theorem impactGameMatrix_eq_weightedMatrix (t : Fin n → ℝ) :
    impactGameMatrix G θ c t = weightedMatrix G c 1 ((c + 1) / 2 * G 0 + 2 * θ) t := by
  ext i j
  simp only [impactGameMatrix, pastPropagatorMatrix, propagatorMatrix, weightedMatrix,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
  rcases lt_trichotomy j i with h | rfl | h
  · simp only [ite_eq_right h.ne, ite_eq_right h.ne', ite_eq_left h]
    ring
  · simp only [ite_true, sub_self, abs_zero]
    ring
  · simp only [ite_eq_right h.ne, ite_eq_right h.ne', ite_eq_right h.not_gt]
    ring

/-- With a positive definite propagator matrix the equilibrium equations have one solution, of
positive total, at every cost `θ ≥ 0`. -/
theorem isUnit_det_impactGameMatrix {t : Fin n → ℝ} (hΓ : (propagatorMatrix G t).PosDef)
    (hθ : 0 ≤ θ) (hc : 0 ≤ c) :
    IsUnit (impactGameMatrix G θ c t).det ∧
      ∀ x : Fin n → ℝ, x ≠ 0 → impactGameMatrix G θ c t *ᵥ x = 1 → 0 < ∑ i, x i := by
  rw [impactGameMatrix_eq_weightedMatrix]
  have hD : (c + 1) / 2 * G 0 ≤ (c + 1) / 2 * G 0 + 2 * θ := by linarith
  have h := (posDef_propagatorMatrix_iff G t).1 hΓ
  have hc' : 0 < c + 1 := by linarith
  refine ⟨isUnit_det_weightedMatrix_of_quadForm_pos h hc' hD, fun x hx hMx ↦ ?_⟩
  have := sum_mul_weightedMatrix_mulVec_pos_of_quadForm_pos h hc' hD hx
  simpa [hMx] using this

/-- A vector of total one that the matrix of the game maps to a constant vector is the vector of
the equilibrium fractions. -/
theorem equilibriumFractions_eq_of_mulVec {t y : Fin n → ℝ} {k : ℝ}
    (hM : IsUnit (impactGameMatrix G θ c t).det)
    (hy : impactGameMatrix G θ c t *ᵥ y = fun _ ↦ k) (h1 : ∑ i, y i = 1) :
    equilibriumFractions G θ c t = y := by
  have h2 : k • ((impactGameMatrix G θ c t)⁻¹ *ᵥ 1) = y := by
    have h3 : (fun _ ↦ k : Fin n → ℝ) = k • 1 := by
      ext
      simp
    rw [← mulVec_smul, ← h3, ← hy, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  have h4 : k * ∑ j, ((impactGameMatrix G θ c t)⁻¹ *ᵥ 1) j = 1 := by
    rw [mul_sum, ← h1]
    exact sum_congr rfl fun j _ ↦ congrFun h2 j
  have h5 := right_ne_zero_of_mul (h4.trans_ne one_ne_zero)
  funext i
  rw [equilibriumFractions, ← congrFun h2 i, Pi.smul_apply, smul_eq_mul, div_eq_iff h5]
  linear_combination (-((impactGameMatrix G θ c t)⁻¹ *ᵥ 1) i) * h4

private theorem equilibriumFractions_neg_iff {t : Fin n → ℝ} (hΓ : (propagatorMatrix G t).PosDef)
    (hθ : 0 ≤ θ) (hc : 0 ≤ c) :
    (∃ i, equilibriumFractions G θ c t i < 0) ↔
      ∃ x : Fin n → ℝ, weightedMatrix G c 1 ((c + 1) / 2 * G 0 + 2 * θ) t *ᵥ x = 1 ∧
        ∃ i, x i < 0 := by
  obtain ⟨hdet, hsum⟩ := isUnit_det_impactGameMatrix hΓ hθ hc
  rw [← impactGameMatrix_eq_weightedMatrix]
  have hsol := mulVec_inv_one hdet
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨_, hsol, i, ?_⟩
    have hne : (impactGameMatrix G θ c t)⁻¹ *ᵥ (1 : Fin n → ℝ) ≠ 0 := by
      intro h0
      simp [equilibriumFractions, h0] at hi
    exact neg_of_div_neg_left hi (hsum _ hne hsol).le
  · rintro ⟨x, hx, i, hi⟩
    refine ⟨i, ?_⟩
    rw [equilibriumFractions, inv_mulVec_one_eq hdet hx]
    exact div_neg_of_neg_of_pos hi (hsum x (by rintro rfl; simp at hi) hx)

private theorem exists_equilibriumFractions_neg_iff
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef)
    (hθ : 0 ≤ θ) (hc : 0 ≤ c) :
    (∃ (n : ℕ) (t : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧
      ∃ i, equilibriumFractions G θ c t i < 0) ↔
      HasNegativeEntry G c 1 ((c + 1) / 2 * G 0 + 2 * θ) :=
  exists_congr fun n ↦ exists_congr fun t ↦ and_congr_right fun ht ↦ and_congr_right fun _ ↦
    equilibriumFractions_neg_iff (hΓ n t ht.injective) hθ hc

/-- **No transaction cost stops the back-and-forth trading when impact decay starts flat.** Let
the kernel be strictly positive definite, nonnegative, nonincreasing and not constant, with right
derivative `0` at `0`. For every weight `c > 0`, so for every number of traders with equal
positions, and every transaction cost `θ ≥ 0` there is a grid of dates on which the equilibrium
contains an order of the wrong sign. -/
theorem exists_equilibriumFractions_neg
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef)
    (hG₀ : ∀ s, 0 ≤ s → 0 ≤ G s) (hanti : AntitoneOn G (Set.Ici 0))
    (hne : ∃ s, 0 < s ∧ G s ≠ G 0) (hd : HasDerivWithinAt G 0 (Set.Ici 0) 0)
    (hc : 0 < c) (hθ : 0 ≤ θ) :
    ∃ (n : ℕ) (t : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧
      ∃ i, equilibriumFractions G θ c t i < 0 :=
  (exists_equilibriumFractions_neg_iff hΓ hθ hc.le).2
    (hasNegativeEntry_of_flat ((posDefKernel_iff_posDef G).2 hΓ) hG₀ hanti hne hd hc one_pos
      (by linarith))

/-- **The critical cost decides for all larger costs.** If at some transaction cost at least
`|c - 1| / 4 · G 0` the equilibrium never trades in the wrong direction, on any grid, then it never
does at `|c - 1| / 4 · G 0` either. -/
theorem equilibriumFractions_nonneg_critical
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef)
    (hG : ContinuousOn G (Set.Ici 0)) (hc : 0 ≤ c) (hθ : |c - 1| / 4 * G 0 ≤ θ)
    (H : ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t → (∀ i, 0 ≤ t i) →
      ∀ i, 0 ≤ equilibriumFractions G θ c t i) :
    ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t → (∀ i, 0 ≤ t i) →
      ∀ i, 0 ≤ equilibriumFractions G (|c - 1| / 4 * G 0) c t i := by
  have hΓ' := (posDefKernel_iff_posDef G).2 hΓ
  have ha := hΓ'.apply_zero_pos
  have hθ₀ : 0 ≤ |c - 1| / 4 * G 0 := mul_nonneg (by positivity) ha.le
  intro n t ht ht0 i
  by_contra hi
  have h1 := (exists_equilibriumFractions_neg_iff hΓ hθ₀ hc).1 ⟨n, t, ht, ht0, i, not_le.1 hi⟩
  have h2 : HasNegativeEntry G c 1 ((c + 1) / 2 * G 0 + 2 * θ) := by
    rcases le_total 1 c with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ c - 1)] at h1 hθ
      have h3 : (c + 1) / 2 * G 0 + 2 * ((c - 1) / 4 * G 0) = c * G 0 := by ring
      rw [h3] at h1
      exact h1.of_le hΓ' hG zero_le_one h (by linarith) (by linarith)
    · rw [abs_of_nonpos (by linarith : c - 1 ≤ 0)] at h1 hθ
      have h3 : (c + 1) / 2 * G 0 + 2 * (-(c - 1) / 4 * G 0) = 1 * G 0 := by ring
      rw [h3] at h1
      exact (h1.reverse.of_le hΓ' hG hc h one_pos (by linarith)).reverse
  obtain ⟨m, s, hs, hs0, j, hj⟩ := (exists_equilibriumFractions_neg_iff hΓ (hθ₀.trans hθ) hc).2 h2
  exact (H m s hs hs0 j).not_gt hj

/-! ### One trader with transaction costs -/

/-- At distinct dates a quadratic transaction cost `θ` is the same as a memoryless part `2 θ` of the
kernel. -/
theorem propagatorMatrix_add_memorylessKernel (G : ℝ → ℝ) (θ : ℝ) {t : Fin n → ℝ}
    (ht : Function.Injective t) :
    propagatorMatrix (fun s ↦ G s + memorylessKernel (2 * θ) s) t = impactGameMatrix G θ 1 t := by
  ext i j
  simp only [impactGameMatrix, propagatorMatrix, sub_self, zero_smul, add_zero, Matrix.add_apply,
    Matrix.zero_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply,
    memorylessKernel, abs_eq_zero, sub_eq_zero, ht.eq_iff, mul_ite, mul_one, mul_zero]

theorem impactCost_add_memorylessKernel (G : ℝ → ℝ) (θ : ℝ) {t : Fin n → ℝ}
    (ht : Function.Injective t) (x : Fin n → ℝ) :
    impactCost (fun s ↦ G s + memorylessKernel (2 * θ) s) t x =
      impactCost G t x + θ * ∑ i, x i ^ 2 := by
  rw [impactCost_eq_half_quadForm _ ht, impactCost_eq_half_quadForm _ ht,
    propagatorMatrix_add_memorylessKernel G θ ht]
  simp only [impactGameMatrix, sub_self, zero_smul, add_zero, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : x ⬝ᵥ x = ∑ i, x i ^ 2 := sum_congr rfl fun i _ ↦ (sq (x i)).symm
  rw [h1]
  ring

/-- The fractions for `c = 1` are the cheapest way for a single trader to trade one unit when each
order `xᵢ` costs `θ xᵢ²` on top of its price impact. -/
theorem isMinOn_impactCost_add_iff {t : Fin n → ℝ} (ht : Function.Injective t) (hn : 0 < n)
    (hΓ : (propagatorMatrix G t).PosDef) (hθ : 0 ≤ θ) {x : Fin n → ℝ} (hx : ∑ i, x i = 1) :
    IsMinOn (fun y ↦ impactCost G t y + θ * ∑ i, y i ^ 2) {y | ∑ i, y i = 1} x ↔
      x = equilibriumFractions G θ 1 t := by
  have hA := propagatorMatrix_add_memorylessKernel G θ ht
  have hpos (y : Fin n → ℝ) (hy : y ≠ 0) : 0 < y ⬝ᵥ (impactGameMatrix G θ 1 t *ᵥ y) := by
    rw [impactGameMatrix_eq_weightedMatrix]
    exact sum_mul_weightedMatrix_mulVec_pos_of_quadForm_pos ((posDef_propagatorMatrix_iff G t).1 hΓ)
      (by norm_num) (by linarith) hy
  have hpd : (propagatorMatrix (fun s ↦ G s + memorylessKernel (2 * θ) s) t).PosDef :=
    posDef_iff_dotProduct_mulVec.2 ⟨propagatorMatrix_isHermitian _ t, fun y hy ↦ by
      rw [star_trivial, hA]
      exact hpos y hy⟩
  obtain ⟨hdet, hsum⟩ := isUnit_det_impactGameMatrix (c := 1) hΓ hθ zero_le_one
  have hsol := mulVec_inv_one hdet
  set z := (impactGameMatrix G θ 1 t)⁻¹ *ᵥ (1 : Fin n → ℝ) with hz
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hsol
    exact zero_ne_one (congrFun hsol ⟨0, hn⟩)
  have hS := hsum z hz0 hsol
  have he : equilibriumFractions G θ 1 t = (∑ j, z j)⁻¹ • z := by
    funext i
    rw [equilibriumFractions, ← hz, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have he1 : ∑ i, equilibriumFractions G θ 1 t i = 1 := by
    rw [he]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hS.ne'
  have hstat : (0 : Fin n → ℝ) + propagatorMatrix (fun s ↦ G s + memorylessKernel (2 * θ) s) t *ᵥ
      equilibriumFractions G θ 1 t = (∑ j, z j)⁻¹ • (1 : Fin n → ℝ) := by
    rw [hA, he, mulVec_smul, hsol, zero_add]
  have hgap {y : Fin n → ℝ} (hy : ∑ i, y i = 1) :=
    add_impactCost_sub_eq_quadratic_of_stationary ht hstat (hy.trans he1.symm)
  simp only [zero_dotProduct, zero_add, impactCost_add_memorylessKernel G θ ht, hA] at hgap
  constructor
  · intro hmin
    by_contra hne
    have h1 := hpos _ (sub_ne_zero.2 hne)
    have h2 := isMinOn_iff.1 hmin _ he1
    linarith [hgap hx]
  · rintro rfl
    refine isMinOn_iff.2 fun y hy ↦ ?_
    have h1 : 0 ≤ (y - equilibriumFractions G θ 1 t) ⬝ᵥ
        (impactGameMatrix G θ 1 t *ᵥ (y - equilibriumFractions G θ 1 t)) := by
      rcases eq_or_ne (y - equilibriumFractions G θ 1 t) 0 with h0 | h0
      · rw [h0, zero_dotProduct]
      · exact (hpos _ h0).le
    linarith [hgap hy]

/-! ### The Gaussian kernel -/

/-- The Gaussian kernel leaves an order of the wrong sign on some grid at every transaction cost,
for every number of traders with equal positions. -/
theorem exists_equilibriumFractions_gaussian_neg {ρ : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hθ : 0 ≤ θ) :
    ∃ (n : ℕ) (t : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧
      ∃ i, equilibriumFractions (fun s ↦ Real.exp (-ρ * s ^ 2)) θ c t i < 0 :=
  exists_equilibriumFractions_neg ((posDefKernel_iff_posDef _).1 (posDefKernel_gaussian hρ))
    (fun _ _ ↦ (Real.exp_pos _).le) (antitoneOn_gaussian hρ) (exists_gaussian_ne hρ)
    (hasDerivWithinAt_gaussian ρ) hc hθ

end MathFinLib.Propagator

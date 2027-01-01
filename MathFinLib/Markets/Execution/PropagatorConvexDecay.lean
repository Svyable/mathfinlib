/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Markets.Execution.PropagatorNoManipulation
public import MathFinLib.Probability.Analysis.ConvexDecayKernel

/-!
# Convex decay of price impact: no manipulation, and least-cost orders of one sign

In the propagator model of transient price impact (`impactCost`), let the decay kernel `G` be
convex and nonincreasing on `[0, ∞)`. Then no round trip at distinct dates has negative cost, and
if `G` is nonnegative no schedule has. If `G` is also not constant, there is one vector of
nonnegative fractions, of sum one, such that the only least-cost schedule of total `V` trades
those fractions of `V` (`exists_fractions_isMinOn_impactCost_iff`). The competing schedules may
mix purchases and sales; the best one never does, so the kernel admits no transaction-triggered
manipulation. For strictly convex `G` every fraction is positive.

Positive definiteness alone does not give this. At three equally spaced dates whose round trips
all have positive cost, the least-cost orders have one sign exactly when `G` is convex across the
three distances, `2 G h ≤ G 0 + G (2 h)` (`three_dates_nonneg_iff`). The kernel
`hingeKernel s = max (min (3 - s) (4 - 2 s)) 0` is nonnegative and nonincreasing with a positive
definite propagator matrix at the dates `0, 1, 2`, and the cheapest way to buy one unit there is
to buy one, sell one and buy one (`hingeKernel_isMinOn_iff`).

## Main definitions

* `hingeKernel`: a nonincreasing kernel whose decay accelerates.

## Main results

* `noRoundTripManipulation_of_convexOn`, `noPriceManipulation_of_convexOn`.
* `posDef_propagatorMatrix_of_convexOn`: a nonconstant kernel has positive definite matrices.
* `exists_fractions_isMinOn_impactCost_iff`, `exists_pos_fractions_isMinOn_impactCost_iff`: the
  least-cost schedules of every total.
* `mul_nonneg_of_isMinOn_impactCost`: any two orders of a least-cost schedule have the same sign.
* `isMinOn_impactCost_three_dates_iff`, `three_dates_nonneg_iff`: three equally spaced dates.
* `hingeKernel_isMinOn_iff`, `posDef_propagatorMatrix_hingeKernel`: convexity cannot be dropped.

## What is not proved

Dates are finitely many and fixed in advance, and schedules are deterministic. The choice of the
dates and the continuous-time limit are not treated.

## References

* [Alfonsi, Schied and Slynko, *Order book resilience, price manipulation, and the positive
  portfolio problem*][AlfonsiSchiedSlynko2012], §2
* [Gatheral, *No-dynamic-arbitrage and market impact*][Gatheral2010], §2

## Tags

price impact, propagator, convex decay, transaction-triggered price manipulation,
optimal execution, JEL G14, MSC 91G80, MSC 42A82
-/

@[expose] public section

namespace MathFinLib.Propagator

open Finset Matrix

variable {n : ℕ} {G : ℝ → ℝ} {t : Fin n → ℝ}

private theorem impactCost_eq_half_sum (G : ℝ → ℝ) (ht : Function.Injective t) (x : Fin n → ℝ) :
    impactCost G t x = 1 / 2 * ∑ i, ∑ j, x i * x j * G |t i - t j| := by
  rw [impactCost_eq_half_quadForm G ht, quadForm_propagatorMatrix]

private theorem isMinOn_impactCost_iff (G : ℝ → ℝ) (ht : Function.Injective t)
    (s : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    IsMinOn (impactCost G t) s x ↔
      IsMinOn (fun z : Fin n → ℝ ↦ ∑ i, ∑ j, z i * z j * G |t i - t j|) s x := by
  simp only [isMinOn_iff, impactCost_eq_half_sum G ht]
  exact forall₂_congr fun z _ ↦ mul_le_mul_iff_of_pos_left (by norm_num)

/-! ### No manipulation -/

/-- **A convex nonincreasing decay kernel admits no round-trip manipulation**, whatever its
sign. -/
theorem noRoundTripManipulation_of_convexOn (hG : ConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) : NoRoundTripManipulation G := fun _ t ht x hx ↦ by
  rw [impactCost_eq_half_sum G ht]
  exact mul_nonneg (by norm_num) (ConvexDecay.quadForm_nonneg_of_sum_eq_zero hG hA t hx)

/-- Without round-trip manipulation the impact never exceeds its initial level, so some decay
condition is needed in `noRoundTripManipulation_of_convexOn`: a purchase and a sale of one unit at
distance `d` cost `G 0 - G d`. -/
theorem NoRoundTripManipulation.apply_le_apply_zero (h : NoRoundTripManipulation G) {d : ℝ}
    (hd : 0 < d) : G d ≤ G 0 := by
  have ht : Function.Injective (![0, d] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [hd.ne, hd.ne'] at hij ⊢
  have hcost := h 2 ![0, d] ht ![1, -1] (by simp)
  rw [impactCost_eq_half_sum G ht] at hcost
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, sub_self, abs_zero, zero_sub,
    sub_zero, abs_neg, abs_of_pos hd] at hcost
  linarith

/-- **A nonnegative convex nonincreasing decay kernel admits no price manipulation.** -/
theorem noPriceManipulation_of_convexOn (hG : ConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) (h0 : ∀ d, 0 ≤ d → 0 ≤ G d) : NoPriceManipulation G :=
  fun _ t ht x ↦ by
    rw [impactCost_eq_half_sum G ht]
    exact mul_nonneg (by norm_num) (ConvexDecay.quadForm_nonneg hG hA h0 t x)

/-- A nonnegative, nonconstant, convex nonincreasing decay kernel has a positive definite
propagator matrix at distinct dates. -/
theorem posDef_propagatorMatrix_of_convexOn (hG : ConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) (h0 : ∀ d, 0 ≤ d → 0 ≤ G d)
    (hne : ∃ d, 0 ≤ d ∧ G d ≠ G 0) (ht : Function.Injective t) :
    (propagatorMatrix G t).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨propagatorMatrix_isHermitian G t, fun {x} hx ↦ ?_⟩
  rw [star_trivial, quadForm_propagatorMatrix]
  exact ConvexDecay.quadForm_pos hG hA h0 hne ht hx

/-! ### Least-cost schedules -/

/-- **One vector of nonnegative fractions gives the least-cost schedule of every total.** For a
nonconstant convex nonincreasing decay kernel and distinct dates there are fractions `y ≥ 0` of
sum one such that, among all signed schedules of total `V`, the only one of least impact cost is
`V • y`. -/
theorem exists_fractions_isMinOn_impactCost_iff [NeZero n] (hG : ConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) (hne : ∃ d, 0 ≤ d ∧ G d ≠ G 0)
    (ht : Function.Injective t) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ (V : ℝ) (x : Fin n → ℝ),
      (∑ i, x i = V ∧ IsMinOn (impactCost G t) {z | ∑ i, z i = V} x) ↔ x = V • y := by
  simp only [isMinOn_impactCost_iff G ht]
  exact ConvexDecay.exists_weights_isMinOn_iff hG hA hne ht

/-- **For a strictly convex decay kernel the least-cost schedule trades at every date**, always
in the direction of the total. -/
theorem exists_pos_fractions_isMinOn_impactCost_iff [NeZero n]
    (hG : StrictConvexOn ℝ (Set.Ici 0) G) (hA : AntitoneOn G (Set.Ici 0))
    (ht : Function.Injective t) :
    ∃ y : Fin n → ℝ, (∀ i, 0 < y i) ∧ ∑ i, y i = 1 ∧ ∀ (V : ℝ) (x : Fin n → ℝ),
      (∑ i, x i = V ∧ IsMinOn (impactCost G t) {z | ∑ i, z i = V} x) ↔ x = V • y := by
  simp only [isMinOn_impactCost_iff G ht]
  exact ConvexDecay.exists_pos_weights_isMinOn_iff hG hA ht

/-- **No transaction-triggered manipulation**: under a nonconstant convex nonincreasing decay
kernel, no least-cost schedule contains both a purchase and a sale. -/
theorem mul_nonneg_of_isMinOn_impactCost (hG : ConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) (hne : ∃ d, 0 ≤ d ∧ G d ≠ G 0)
    (ht : Function.Injective t) {x : Fin n → ℝ}
    (hx : IsMinOn (impactCost G t) {z | ∑ i, z i = ∑ i, x i} x) (i j : Fin n) :
    0 ≤ x i * x j := by
  have : NeZero n := ⟨fun h ↦ (h ▸ i).elim0⟩
  obtain ⟨y, hy, -, h⟩ := exists_fractions_isMinOn_impactCost_iff hG hA hne ht
  have hxy := (h _ x).1 ⟨rfl, hx⟩
  set V := ∑ i, x i
  rw [hxy]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm]
  exact mul_nonneg (mul_self_nonneg V) (mul_nonneg (hy i) (hy j))

/-! ### Three equally spaced dates: convexity is what keeps the sign -/

private theorem quadForm_three_dates (G : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (x : Fin 3 → ℝ) :
    x ⬝ᵥ propagatorMatrix G ![0, h, 2 * h] *ᵥ x =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * G 0 + 2 * (x 0 * x 1 + x 1 * x 2) * G h +
        2 * (x 0 * x 2) * G (2 * h) := by
  have h1 : |h - 2 * h| = h := by rw [abs_of_neg (by linarith)]; ring
  have h2 : |2 * h - h| = h := by rw [abs_of_pos (by linarith)]; ring
  have h3 : |2 * h| = 2 * h := abs_of_pos (by linarith)
  rw [quadForm_propagatorMatrix]
  simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, Matrix.cons_val, sub_self, abs_zero,
    zero_sub, sub_zero, abs_neg, h1, h2, h3, abs_of_pos hh]
  ring

private theorem impactCost_three_dates (G : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (x : Fin 3 → ℝ) :
    impactCost G ![0, h, 2 * h] x =
      1 / 2 * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * G 0 + 2 * (x 0 * x 1 + x 1 * x 2) * G h +
        2 * (x 0 * x 2) * G (2 * h)) := by
  have ht : Function.Injective (![0, h, 2 * h] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  rw [impactCost_eq_half_quadForm G ht, quadForm_three_dates G hh]

/-- **The least-cost schedule at three equally spaced dates.** If every nonzero round trip at the
dates `0, h, 2h` has positive cost, the least-cost schedule of total `V` is proportional to
`(G 0 - G h, G 0 + G (2h) - 2 G h, G 0 - G h)`. No shape of `G` is assumed. -/
theorem isMinOn_impactCost_three_dates_iff {h : ℝ} (hh : 0 < h)
    (hpos : ∀ x : Fin 3 → ℝ, ∑ i, x i = 0 → x ≠ 0 → 0 < impactCost G ![0, h, 2 * h] x)
    (V : ℝ) (x : Fin 3 → ℝ) :
    (∑ i, x i = V ∧ IsMinOn (impactCost G ![0, h, 2 * h]) {z | ∑ i, z i = V} x) ↔
      x = (V / (3 * G 0 + G (2 * h) - 4 * G h)) •
        ![G 0 - G h, G 0 + G (2 * h) - 2 * G h, G 0 - G h] := by
  have ht : Function.Injective (![0, h, 2 * h] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  have hpos' (z : Fin 3 → ℝ) (hz : ∑ i, z i = 0) (hz0 : z ≠ 0) :
      0 < ∑ i, ∑ j, z i * z j *
        G |(![0, h, 2 * h] : Fin 3 → ℝ) i - (![0, h, 2 * h] : Fin 3 → ℝ) j| := by
    have := hpos z hz hz0
    rw [impactCost_eq_half_sum G ht] at this
    linarith
  have hD : 0 < 3 * G 0 + G (2 * h) - 4 * G h := by
    have := hpos ![1, -2, 1] (by norm_num [Fin.sum_univ_three])
      (fun h0 ↦ by simpa using congrFun h0 0)
    rw [impactCost_three_dates G hh] at this
    simp only [cons_val_zero, cons_val_one, Matrix.cons_val] at this
    linarith
  set D := 3 * G 0 + G (2 * h) - 4 * G h with hDdef
  have h1 : |h - 2 * h| = h := by rw [abs_of_neg (by linarith)]; ring
  have h2 : |2 * h - h| = h := by rw [abs_of_pos (by linarith)]; ring
  have h3 : |2 * h| = 2 * h := abs_of_pos (by linarith)
  rw [isMinOn_impactCost_iff G ht, div_eq_mul_inv, mul_smul]
  refine ConvexDecay.isMinOn_quadForm_iff_eq_smul
    (l := D⁻¹ * (G 0 * (G 0 - G h) + G h * (G 0 + G (2 * h) - 2 * G h) +
      G (2 * h) * (G 0 - G h))) hpos' ?_ (fun k ↦ ?_) V x
  · simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one,
      Matrix.cons_val, ← mul_add]
    rw [inv_mul_eq_one₀ hD.ne', hDdef]
    ring
  · fin_cases k <;>
      simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, cons_val_zero, cons_val_one, Matrix.cons_val, sub_self, abs_zero, zero_sub,
        sub_zero, abs_neg, h1, h2, h3, abs_of_pos hh] <;>
      ring

/-- **The sign of the middle order is the convexity of the decay.** If every nonzero round trip at
the dates `0, h, 2h` has positive cost, the cheapest way to buy one unit contains no sale exactly
when `2 G h ≤ G 0 + G (2h)`. -/
theorem three_dates_nonneg_iff {h : ℝ} (hh : 0 < h)
    (hpos : ∀ x : Fin 3 → ℝ, ∑ i, x i = 0 → x ≠ 0 → 0 < impactCost G ![0, h, 2 * h] x)
    {x : Fin 3 → ℝ} (hx : ∑ i, x i = 1)
    (hmin : IsMinOn (impactCost G ![0, h, 2 * h]) {z | ∑ i, z i = 1} x) :
    (∀ i, 0 ≤ x i) ↔ 2 * G h ≤ G 0 + G (2 * h) := by
  have hform (z : Fin 3 → ℝ) (hz : ∑ i, z i = 0) (hz0 : z ≠ 0) :
      0 < (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * G 0 + 2 * (z 0 * z 1 + z 1 * z 2) * G h +
        2 * (z 0 * z 2) * G (2 * h) := by
    have := hpos z hz hz0
    rw [impactCost_three_dates G hh] at this
    linarith
  have h1 := hform ![1, -1, 0] (by norm_num [Fin.sum_univ_three])
    (fun h0 ↦ by simpa using congrFun h0 0)
  have h2 := hform ![1, -2, 1] (by norm_num [Fin.sum_univ_three])
    (fun h0 ↦ by simpa using congrFun h0 0)
  simp only [cons_val_zero, cons_val_one, Matrix.cons_val] at h1 h2
  have hD : 0 < 1 / (3 * G 0 + G (2 * h) - 4 * G h) := one_div_pos.2 (by linarith)
  have hend : 0 ≤ G 0 - G h := by linarith
  rw [(isMinOn_impactCost_three_dates_iff hh hpos 1 x).1 ⟨hx, hmin⟩]
  constructor
  · intro hall
    have hmid : 0 ≤ 1 / (3 * G 0 + G (2 * h) - 4 * G h) * (G 0 + G (2 * h) - 2 * G h) := hall 1
    linarith [nonneg_of_mul_nonneg_right hmid hD]
  · intro hconv i
    have hmid : 0 ≤ G 0 + G (2 * h) - 2 * G h := by linarith
    fin_cases i
    exacts [mul_nonneg hD.le hend, mul_nonneg hD.le hmid, mul_nonneg hD.le hend]

/-- A nonnegative nonincreasing decay kernel whose decay accelerates: it falls at rate `1` until
distance `1`, then at rate `2` until it vanishes at distance `2`. -/
noncomputable def hingeKernel (s : ℝ) : ℝ := max (min (3 - s) (4 - 2 * s)) 0

theorem antitone_hingeKernel : Antitone hingeKernel := fun _ _ hab ↦
  max_le_max (min_le_min (by linarith) (by linarith)) le_rfl

theorem hingeKernel_nonneg (s : ℝ) : 0 ≤ hingeKernel s := le_max_right _ _

private theorem hingeKernel_zero : hingeKernel 0 = 3 := by norm_num [hingeKernel]

private theorem hingeKernel_one : hingeKernel 1 = 2 := by norm_num [hingeKernel]

private theorem hingeKernel_two : hingeKernel 2 = 0 := by norm_num [hingeKernel]

/-- The accelerating kernel has a positive definite propagator matrix at the dates `0, 1, 2`. -/
theorem posDef_propagatorMatrix_hingeKernel :
    (propagatorMatrix hingeKernel ![0, 1, 2]).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨propagatorMatrix_isHermitian _ _, fun {x} hx ↦ ?_⟩
  have hform := quadForm_three_dates hingeKernel one_pos x
  rw [mul_one, hingeKernel_zero, hingeKernel_one, hingeKernel_two] at hform
  rw [star_trivial, hform]
  have hsq : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i, mem_univ i, sq_pos_iff.2 hi⟩
  rw [Fin.sum_univ_three] at hsq
  nlinarith [sq_nonneg (17 * x 1 + 12 * (x 0 + x 2)), sq_nonneg (x 0 - x 2), sq_nonneg (x 0),
    sq_nonneg (x 2)]

/-- **Convexity cannot be dropped.** Under the nonnegative nonincreasing kernel `hingeKernel`,
whose propagator matrix at the dates `0, 1, 2` is positive definite, the only least-cost schedule
of total `V` trades `V`, then `-V`, then `V`. -/
theorem hingeKernel_isMinOn_iff (V : ℝ) (x : Fin 3 → ℝ) :
    (∑ i, x i = V ∧ IsMinOn (impactCost hingeKernel ![0, 1, 2]) {z | ∑ i, z i = V} x) ↔
      x = V • ![1, -1, 1] := by
  have hpos (z : Fin 3 → ℝ) (_ : ∑ i, z i = 0) (hz0 : z ≠ 0) :
      0 < impactCost hingeKernel ![0, 1, 2 * 1] z := by
    have hform := quadForm_three_dates hingeKernel one_pos z
    have := posDef_propagatorMatrix_hingeKernel.dotProduct_mulVec_pos hz0
    rw [star_trivial, ← mul_one (2 : ℝ), hform] at this
    rw [impactCost_three_dates hingeKernel one_pos]
    exact mul_pos one_half_pos this
  have h := isMinOn_impactCost_three_dates_iff one_pos hpos V x
  rw [mul_one, hingeKernel_zero, hingeKernel_one, hingeKernel_two] at h
  have hV : (V / (3 * 3 + 0 - 4 * 2)) • (![3 - 2, 3 + 0 - 2 * 2, 3 - 2] : Fin 3 → ℝ) =
      V • ![1, -1, 1] := by norm_num
  rwa [hV] at h

end MathFinLib.Propagator

/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Probability.Analysis.FlatDecayKernel
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice

/-!
# Kernels close to an exponential: positive solutions without convexity

Let `G(s) = e^(-ρ s) g(s)` be a strictly positive definite kernel on `[0, ∞)`, and let `M` be the
matrix with diagonal `D` and entries `G |tᵢ - tⱼ|`, weighted by `p > 1` for the earlier dates and by
`1` for the later ones (`FlatDecay.weightedMatrix`). For a pure exponential, `g` constant, the
solution of `M x = 1` is positive on every grid once `D ≥ p G 0`. This module shows that the same
holds when `g` only changes slowly against the discount,

`|g(s + h) - g(s)| ≤ λ g(0) (1 - e^(-ρ h))`, with `3 λ (p + 3) < (p - 1) (1 - λ)`.

No convexity is assumed, and `OscillatingKernel` has a kernel of this kind that is not convex.

The proof follows the discounted total `F` of the entries still to come. The difference of two
neighbouring rows bounds `F` from above, backward in time, by a fixed multiple of the next entry
plus a number below `1 / 2` (`step_bounds`), and then each entry from below. This needs entries that
are nonnegative. They are, because the solution stays positive along the segment from the identity
matrix to `M`, by the intermediate value theorem (`pos_of_forall_nonneg_pos`).

## Main definitions

* `behind`, `ahead`: discounted totals of the entries up to a date and after it.

## Main results

* `weightedMatrix_pos`: the solution of `M x = 1` is positive on every grid.
* `pos_of_forall_nonneg_pos`: for a matrix with positive quadratic form, a solution is positive if
  nonnegative solutions at all larger diagonals are.

## What is not proved

The condition on `λ` is sufficient, not sharp. It fails at `p = 1`, and the weights are in this
order: more for the earlier dates.

## References

* [Deep and Rachev, *The critical transaction cost in market impact games: a proof for convex decay
  kernels, and counterexamples*][DeepRachev2026], Theorem 2.1 (convex kernels) and Question 4.4

## Tags

positive definite kernel, exponential kernel, linear recursion, JEL C61, MSC 15B48, MSC 42A82
-/

@[expose] public section

namespace MathFinLib.NearExponential

open Finset Matrix FlatDecay

/-! ### Discounted sums along a sequence of dates -/

variable {n i : ℕ} {g : ℝ → ℝ} {T X : ℕ → ℝ} {ρ lam p E : ℝ}

/-- The discounted total of the entries up to date `i`. -/
noncomputable def behind (ρ : ℝ) (T X : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (i + 1), Real.exp (-ρ * (T i - T j)) * X j

/-- The discounted total of the entries after date `i`. -/
noncomputable def ahead (ρ : ℝ) (T X : ℕ → ℝ) (n i : ℕ) : ℝ :=
  ∑ j ∈ Ico (i + 1) n, Real.exp (-ρ * (T j - T i)) * X j

theorem behind_succ (i : ℕ) : behind ρ T X (i + 1) =
    X (i + 1) + Real.exp (-ρ * (T (i + 1) - T i)) * behind ρ T X i := by
  rw [behind, sum_range_succ, sub_self, mul_zero, Real.exp_zero, one_mul, add_comm, behind, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

theorem ahead_eq (hi : i + 1 < n) : ahead ρ T X n i =
    Real.exp (-ρ * (T (i + 1) - T i)) * (X (i + 1) + ahead ρ T X n (i + 1)) := by
  rw [ahead, sum_eq_sum_Ico_succ_bot hi, mul_add, ahead, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

theorem ahead_last (hi : n ≤ i + 1) : ahead ρ T X n i = 0 := by
  rw [ahead, Ico_eq_empty_of_le hi, sum_empty]

/-- Moving from date `i` to date `i + 1` changes the weighted past by little more than the
discount. -/
private theorem past_step (hg₀ : g 0 = 1)
    (hg : ∀ s h, 0 ≤ s → 0 ≤ h → |g (s + h) - g s| ≤ lam * (1 - Real.exp (-ρ * h)))
    (hT : ∀ j k, j ≤ k → k < n → T j ≤ T k) (hX : ∀ j < n, 0 ≤ X j) (hi : i + 1 < n) :
    |∑ j ∈ range (i + 1), Real.exp (-ρ * (T (i + 1) - T j)) * g (T (i + 1) - T j) * X j -
      Real.exp (-ρ * (T (i + 1) - T i)) *
        (∑ j ∈ range i, Real.exp (-ρ * (T i - T j)) * g (T i - T j) * X j + X i)| ≤
      lam * (1 - Real.exp (-ρ * (T (i + 1) - T i))) *
        (Real.exp (-ρ * (T (i + 1) - T i)) * behind ρ T X i) := by
  have h1 : ∑ j ∈ range i, Real.exp (-ρ * (T i - T j)) * g (T i - T j) * X j + X i =
      ∑ j ∈ range (i + 1), Real.exp (-ρ * (T i - T j)) * g (T i - T j) * X j := by
    rw [sum_range_succ, sub_self, mul_zero, Real.exp_zero, hg₀, one_mul, one_mul]
  rw [h1, mul_sum, ← sum_sub_distrib, behind, mul_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
  have hj' : j ≤ i := by simpa [Nat.lt_succ_iff] using hj
  have h2 : Real.exp (-ρ * (T (i + 1) - T j)) =
      Real.exp (-ρ * (T (i + 1) - T i)) * Real.exp (-ρ * (T i - T j)) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 := hg (T i - T j) (T (i + 1) - T i) (sub_nonneg.2 (hT j i hj' (by omega)))
    (sub_nonneg.2 (hT i (i + 1) (by omega) hi))
  rw [show T i - T j + (T (i + 1) - T i) = T (i + 1) - T j by ring] at h3
  have h4 : 0 ≤ Real.exp (-ρ * (T (i + 1) - T i)) * (Real.exp (-ρ * (T i - T j)) * X j) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hX j (by omega)))
  calc _ = |(Real.exp (-ρ * (T (i + 1) - T i)) * (Real.exp (-ρ * (T i - T j)) * X j)) *
        (g (T (i + 1) - T j) - g (T i - T j))| := by
        rw [h2]
        ring_nf
    _ ≤ (Real.exp (-ρ * (T (i + 1) - T i)) * (Real.exp (-ρ * (T i - T j)) * X j)) *
        (lam * (1 - Real.exp (-ρ * (T (i + 1) - T i)))) := by
        rw [abs_mul, abs_of_nonneg h4]
        exact mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

/-- A factor that starts at one and varies slowly stays within `λ` of one. -/
theorem abs_sub_one_le_of_slow (hlam : 0 ≤ lam) (hg₀ : g 0 = 1)
    (hg : ∀ s h, 0 ≤ s → 0 ≤ h → |g (s + h) - g s| ≤ lam * (1 - Real.exp (-ρ * h)))
    {s : ℝ} (hs : 0 ≤ s) : |g s - 1| ≤ lam := by
  have h1 := hg 0 s le_rfl hs
  rw [zero_add, hg₀] at h1
  exact h1.trans (mul_le_of_le_one_right hlam (by linarith [Real.exp_pos (-ρ * s)]))

/-- The same for the weighted future. -/
private theorem future_step (hlam : 0 ≤ lam) (hg₀ : g 0 = 1)
    (hg : ∀ s h, 0 ≤ s → 0 ≤ h → |g (s + h) - g s| ≤ lam * (1 - Real.exp (-ρ * h)))
    (hT : ∀ j k, j ≤ k → k < n → T j ≤ T k) (hX : ∀ j < n, 0 ≤ X j) (hi : i + 1 < n)
    {q : ℝ} (hq : q = Real.exp (-ρ * (T (i + 1) - T i))) (hq1 : q ≤ 1) :
    |∑ j ∈ Ico (i + 2) n, Real.exp (-ρ * (T j - T (i + 1))) * g (T j - T (i + 1)) * X j -
      q * ∑ j ∈ Ico (i + 1) n, Real.exp (-ρ * (T j - T i)) * g (T j - T i) * X j +
      q ^ 2 * X (i + 1) - (1 - q ^ 2) * ahead ρ T X n (i + 1)| ≤
      lam * (1 - q) * (q ^ 2 * X (i + 1) + (1 + q + q ^ 2) * ahead ρ T X n (i + 1)) := by
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have hstep : 0 ≤ T (i + 1) - T i := sub_nonneg.2 (hT i (i + 1) (by omega) hi)
  have hXi := hX (i + 1) hi
  have h1 : |g (T (i + 1) - T i) - 1| ≤ lam * (1 - q) := by
    have := hg 0 _ le_rfl hstep
    rwa [zero_add, hg₀, ← hq] at this
  have h2 : ∑ j ∈ Ico (i + 2) n, Real.exp (-ρ * (T j - T (i + 1))) * g (T j - T (i + 1)) * X j -
      q * ∑ j ∈ Ico (i + 1) n, Real.exp (-ρ * (T j - T i)) * g (T j - T i) * X j +
      q ^ 2 * X (i + 1) - (1 - q ^ 2) * ahead ρ T X n (i + 1) =
      -(q ^ 2 * X (i + 1) * (g (T (i + 1) - T i) - 1)) +
      ∑ j ∈ Ico (i + 2) n, Real.exp (-ρ * (T j - T (i + 1))) * X j *
        ((1 - q ^ 2) * (g (T j - T (i + 1)) - 1) +
          q ^ 2 * (g (T j - T (i + 1)) - g (T j - T i))) := by
    have h3 : ∑ j ∈ Ico (i + 2) n, Real.exp (-ρ * (T j - T (i + 1))) * X j *
        ((1 - q ^ 2) * (g (T j - T (i + 1)) - 1) +
          q ^ 2 * (g (T j - T (i + 1)) - g (T j - T i))) =
        ∑ j ∈ Ico (i + 2) n, Real.exp (-ρ * (T j - T (i + 1))) * g (T j - T (i + 1)) * X j -
        q * ∑ j ∈ Ico (i + 2) n, Real.exp (-ρ * (T j - T i)) * g (T j - T i) * X j -
        (1 - q ^ 2) * ahead ρ T X n (i + 1) := by
      rw [ahead, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      have h4 : Real.exp (-ρ * (T j - T i)) = q * Real.exp (-ρ * (T j - T (i + 1))) := by
        rw [hq, ← Real.exp_add]
        ring_nf
      rw [h4]
      ring
    rw [h3, sum_eq_sum_Ico_succ_bot hi, ← hq]
    ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [mul_add (lam * (1 - q))]
  refine add_le_add ?_ ?_
  · have h5 : 0 ≤ q ^ 2 * X (i + 1) := mul_nonneg (sq_nonneg _) hXi
    rw [abs_neg, abs_mul, abs_of_nonneg h5, mul_comm (lam * (1 - q))]
    exact mul_le_mul_of_nonneg_left h1 h5
  · rw [ahead, mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
    obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
    have hs : 0 ≤ T j - T (i + 1) := sub_nonneg.2 (hT _ _ (by omega) hj2)
    have h6 : 0 ≤ Real.exp (-ρ * (T j - T (i + 1))) * X j :=
      mul_nonneg (Real.exp_pos _).le (hX j hj2)
    have h7 := abs_sub_one_le_of_slow hlam hg₀ hg hs
    have h8 := hg _ _ hs hstep
    rw [← hq, show T j - T (i + 1) + (T (i + 1) - T i) = T j - T i by ring, abs_sub_comm] at h8
    have h9 : 0 ≤ 1 - q ^ 2 := by nlinarith
    rw [abs_mul, abs_of_nonneg h6]
    have h10 : |(1 - q ^ 2) * (g (T j - T (i + 1)) - 1) +
        q ^ 2 * (g (T j - T (i + 1)) - g (T j - T i))| ≤
        (1 - q ^ 2) * lam + q ^ 2 * (lam * (1 - q)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h9, abs_of_nonneg (sq_nonneg q)]
      exact add_le_add (mul_le_mul_of_nonneg_left h7 h9)
        (mul_le_mul_of_nonneg_left h8 (sq_nonneg q))
    refine (mul_le_mul_of_nonneg_left h10 h6).trans_eq ?_
    ring

/-- The equations `M x = 1` along a sequence of dates: `p` weights the past, the diagonal is
`p + E`. -/
def Rows (g : ℝ → ℝ) (ρ p E : ℝ) (T X : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i < n, (p + E) * X i +
    p * ∑ j ∈ range i, Real.exp (-ρ * (T i - T j)) * g (T i - T j) * X j +
    ∑ j ∈ Ico (i + 1) n, Real.exp (-ρ * (T j - T i)) * g (T j - T i) * X j = 1

private theorem mass_le (hlam : 0 ≤ lam) (hg₀ : g 0 = 1)
    (hg : ∀ s h, 0 ≤ s → 0 ≤ h → |g (s + h) - g s| ≤ lam * (1 - Real.exp (-ρ * h)))
    (hT : ∀ j k, j ≤ k → k < n → T j ≤ T k) (hX : ∀ j < n, 0 ≤ X j) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hrow : Rows g ρ p E T X n) (hi : i < n) :
    (1 - lam) * (p * behind ρ T X i + ahead ρ T X n i) ≤ 1 := by
  have hlow {s : ℝ} (hs : 0 ≤ s) : 1 - lam ≤ g s := by
    linarith [(abs_le.1 (abs_sub_one_le_of_slow hlam hg₀ hg hs)).1]
  have h1 : (1 - lam) * ∑ j ∈ range i, Real.exp (-ρ * (T i - T j)) * X j ≤
      ∑ j ∈ range i, Real.exp (-ρ * (T i - T j)) * g (T i - T j) * X j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    have h2 := mul_le_mul_of_nonneg_left (hlow (sub_nonneg.2 (hT j i hj'.le hi)))
      (mul_nonneg (Real.exp_pos (-ρ * (T i - T j))).le (hX j (by omega)))
    linarith
  have h3 : (1 - lam) * ahead ρ T X n i ≤
      ∑ j ∈ Ico (i + 1) n, Real.exp (-ρ * (T j - T i)) * g (T j - T i) * X j := by
    rw [ahead, mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
    have h2 := mul_le_mul_of_nonneg_left (hlow (sub_nonneg.2 (hT i j (by omega) hj2)))
      (mul_nonneg (Real.exp_pos (-ρ * (T j - T i))).le (hX j hj2))
    linarith
  have h4 : behind ρ T X i = ∑ j ∈ range i, Real.exp (-ρ * (T i - T j)) * X j + X i := by
    rw [behind, sum_range_succ, sub_self, mul_zero, Real.exp_zero, one_mul]
  have h5 := mul_le_mul_of_nonneg_left h1 hp
  have h6 := mul_nonneg hE (hX i hi)
  have h7 := mul_nonneg hlam (mul_nonneg hp (hX i hi))
  have h8 := hrow i hi
  rw [h4]
  linarith

/-- The difference of two consecutive equations, as for the exponential kernel up to a relative
error `ε`. -/
private theorem step_bounds (hlam : 0 ≤ lam) (hlam1 : lam < 1) (hg₀ : g 0 = 1)
    (hg : ∀ s h, 0 ≤ s → 0 ≤ h → |g (s + h) - g s| ≤ lam * (1 - Real.exp (-ρ * h)))
    (hT : ∀ j k, j ≤ k → k < n → T j ≤ T k) (hX : ∀ j < n, 0 ≤ X j) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hrow : Rows g ρ p E T X n) (hi : i + 1 < n)
    {q ε : ℝ} (hq : q = Real.exp (-ρ * (T (i + 1) - T i))) (hq1 : q ≤ 1)
    (hε : ε * (1 - lam) = 3 * lam) :
    |(p + E - q ^ 2) * X (i + 1) + (1 - q ^ 2) * ahead ρ T X n (i + 1) - q * E * X i - (1 - q)| ≤
      (1 - q) * ε := by
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have h1 := past_step hg₀ hg hT hX hi
  have h2 := future_step hlam hg₀ hg hT hX hi hq hq1
  rw [← hq] at h1
  have h3 := hrow i (by omega)
  have h4 := hrow (i + 1) hi
  have h5 := mass_le hlam hg₀ hg hT hX hp hE hrow (show i < n by omega)
  have h6 := mass_le hlam hg₀ hg hT hX hp hE hrow hi
  have hFi := ahead_eq (ρ := ρ) (T := T) (X := X) hi
  rw [← hq] at hFi
  have hF : 0 ≤ ahead ρ T X n (i + 1) := sum_nonneg fun j hj ↦
    mul_nonneg (Real.exp_pos _).le (hX j (mem_Ico.1 hj).2)
  have hP : 0 ≤ behind ρ T X (i + 1) := sum_nonneg fun j hj ↦
    mul_nonneg (Real.exp_pos _).le (hX j (by have := mem_range.1 hj; omega))
  have hP' : 0 ≤ behind ρ T X i := sum_nonneg fun j hj ↦
    mul_nonneg (Real.exp_pos _).le (hX j (by have := mem_range.1 hj; omega))
  set F := ahead ρ T X n (i + 1)
  set P := behind ρ T X i
  set a := ∑ j ∈ range (i + 1), Real.exp (-ρ * (T (i + 1) - T j)) * g (T (i + 1) - T j) * X j
  set a' := ∑ j ∈ range i, Real.exp (-ρ * (T i - T j)) * g (T i - T j) * X j
  set b := ∑ j ∈ Ico (i + 1 + 1) n, Real.exp (-ρ * (T j - T (i + 1))) * g (T j - T (i + 1)) * X j
  set b' := ∑ j ∈ Ico (i + 1) n, Real.exp (-ρ * (T j - T i)) * g (T j - T i) * X j
  have h7 : (p + E - q ^ 2) * X (i + 1) + (1 - q ^ 2) * F - q * E * X i - (1 - q) =
      -(p * (a - q * (a' + X i)) + (b - q * b' + q ^ 2 * X (i + 1) - (1 - q ^ 2) * F)) := by
    linear_combination h4 - q * h3
  rw [h7, abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hp]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hp) h2).trans ?_
  have h8 : lam * (p * (q * P) + q ^ 2 * X (i + 1) + (1 + q + q ^ 2) * F) ≤ ε := by
    have hκ : 0 < 1 - lam := by linarith
    refine le_of_mul_le_mul_right ?_ hκ
    rw [hε]
    have h9 : (1 - lam) * (p * (q * P) + q ^ 2 * X (i + 1) + q ^ 2 * F) ≤ 1 := by
      have h10 : p * (q * P) + q ^ 2 * X (i + 1) + q ^ 2 * F =
          q * (p * P + ahead ρ T X n i) := by
        rw [hFi]
        ring
      have h11 := mul_le_mul_of_nonneg_left h5 hq0.le
      rw [h10]
      linarith
    have h12 : (1 - lam) * F ≤ 1 := by
      have := mul_nonneg hκ.le (mul_nonneg hp hP)
      linarith
    have h13 : (1 - lam) * ((1 + q) * F) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 1 + q by linarith)
      linarith
    have h14 := mul_le_mul_of_nonneg_left (add_le_add h9 h13) hlam
    linarith
  have h15 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1 - q by linarith)
  linarith

/-- **Nonnegative solutions are positive.** -/
theorem pos_of_rows (hρ : 0 < ρ) (hp : 1 < p) (hE : 0 ≤ E) (hlam : 0 ≤ lam)
    (hlamp : 3 * lam * (p + 3) < (p - 1) * (1 - lam)) (hg₀ : g 0 = 1)
    (hg : ∀ s h, 0 ≤ s → 0 ≤ h → |g (s + h) - g s| ≤ lam * (1 - Real.exp (-ρ * h)))
    (hT : ∀ j k, j < k → k < n → T j < T k) (hX : ∀ j < n, 0 ≤ X j)
    (hrow : Rows g ρ p E T X n) (hi : i < n) : 0 < X i := by
  have hp1 : 0 < p - 1 := by linarith
  have hκ : 0 < 1 - lam := by
    have h1 : 0 ≤ 3 * lam * (p + 3) := by positivity
    exact pos_of_mul_pos_right (h1.trans_lt hlamp) hp1.le
  have hT' (j k : ℕ) (hjk : j ≤ k) (hk : k < n) : T j ≤ T k := by
    rcases hjk.eq_or_lt with rfl | h
    exacts [le_rfl, (hT j k h hk).le]
  obtain ⟨ε, hε⟩ : ∃ ε, ε * (1 - lam) = 3 * lam := ⟨3 * lam / (1 - lam), div_mul_cancel₀ _ hκ.ne'⟩
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left (by rw [hε]; positivity) hκ
  obtain ⟨m, hm⟩ : ∃ m, m * (p + 1) = 1 + ε := ⟨(1 + ε) / (p + 1), div_mul_cancel₀ _ (by linarith)⟩
  have hm0 : 0 ≤ m := nonneg_of_mul_nonneg_left (by rw [hm]; linarith) (by linarith : 0 < p + 1)
  have hm2 : 2 * m < 1 - ε := by
    refine lt_of_mul_lt_mul_right ?_ (mul_nonneg hκ.le (by linarith : 0 ≤ p + 1))
    have h1 : 2 * m * ((1 - lam) * (p + 1)) = 2 * (1 - lam) + 2 * (3 * lam) := by
      rw [← hε]
      linear_combination 2 * (1 - lam) * hm
    have h2 : (1 - ε) * ((1 - lam) * (p + 1)) = (1 - lam) * (p + 1) - 3 * lam * (p + 1) := by
      rw [← hε]
      ring
    rw [h1, h2]
    linarith
  obtain ⟨e, he⟩ : ∃ e, e * (p - 1) = E := ⟨E / (p - 1), div_mul_cancel₀ _ hp1.ne'⟩
  have he0 : 0 ≤ e := nonneg_of_mul_nonneg_left (by rw [he]; exact hE) hp1
  have hq (k : ℕ) (hk : k + 1 < n) : Real.exp (-ρ * (T (k + 1) - T k)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := mul_pos hρ (sub_pos.2 (hT k (k + 1) (by omega) hk))
    linarith
  have hbound (d : ℕ) : ∀ k, k + d + 1 = n → ahead ρ T X n k ≤ m + e * X k := by
    induction d with
    | zero =>
      intro k hk
      rw [ahead_last (by omega)]
      exact add_nonneg hm0 (mul_nonneg he0 (hX k (by omega)))
    | succ d IH =>
      intro k hk
      have hk1 : k + 1 < n := by omega
      have h1 := IH (k + 1) (by omega)
      obtain ⟨q, hqd⟩ : ∃ q, q = Real.exp (-ρ * (T (k + 1) - T k)) := ⟨_, rfl⟩
      have hq0 : 0 < q := hqd ▸ Real.exp_pos _
      have hq1 : q < 1 := hqd ▸ hq k hk1
      have h2 := (abs_le.1 (step_bounds hlam (by linarith) hg₀ hg hT' hX (by linarith) hE hrow hk1
        hqd hq1.le hε)).2
      rw [ahead_eq hk1, ← hqd]
      have hXk := hX k (by omega)
      have hq2 : q ^ 2 < 1 := by nlinarith
      refine le_of_mul_le_mul_left ?_ (show 0 < p - q ^ 2 by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 hq0.le
      have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq0.le hp1.le)
      have h5 : 0 ≤ m * (p * (1 - q) ^ 2) := by positivity
      have h6 : 0 ≤ e * X k * (p * (1 - q ^ 2)) :=
        mul_nonneg (mul_nonneg he0 hXk) (mul_nonneg (by linarith) (by linarith))
      rw [← he] at h3
      have h7 : q * ((1 - q) * ε) = q * (1 - q) * (m * (p + 1) - 1) := by rw [hm]; ring
      rw [h7] at h3
      linarith
  have hbd (k : ℕ) (hk : k < n) := hbound (n - k - 1) k (by omega)
  refine (hX i hi).lt_of_ne fun h0 ↦ ?_
  have h1 := hbd i hi
  rw [← h0, mul_zero, add_zero] at h1
  rcases i with _ | k
  · have h2 := hrow 0 hi
    rw [← h0, mul_zero, sum_range_zero, mul_zero, zero_add, zero_add] at h2
    have h3 : ∑ j ∈ Ico (0 + 1) n, Real.exp (-ρ * (T j - T 0)) * g (T j - T 0) * X j ≤
        (1 + lam) * ahead ρ T X n 0 := by
      rw [ahead, mul_sum]
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨-, hj2⟩ := mem_Ico.1 hj
      have h4 := (abs_le.1 (abs_sub_one_le_of_slow hlam hg₀ hg
        (sub_nonneg.2 (hT' 0 j (by omega) hj2)))).2
      have h5 := mul_le_mul_of_nonneg_left (show g (T j - T 0) ≤ 1 + lam by linarith)
        (mul_nonneg (Real.exp_pos (-ρ * (T j - T 0))).le (hX j hj2))
      linarith
    have h6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + lam by linarith)
    have h7 := mul_nonneg hκ.le hm0
    linarith
  · obtain ⟨q, hqd⟩ : ∃ q, q = Real.exp (-ρ * (T (k + 1) - T k)) := ⟨_, rfl⟩
    have hq0 : 0 < q := hqd ▸ Real.exp_pos _
    have hq1 : q < 1 := hqd ▸ hq k hi
    have h2 := (abs_le.1 (step_bounds hlam (by linarith) hg₀ hg hT' hX (by linarith) hE hrow hi
      hqd hq1.le hε)).1
    rw [← h0, mul_zero, zero_add] at h2
    have h3 := mul_nonneg (mul_nonneg hq0.le hE) (hX k (by omega))
    have h4 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by linarith : 0 ≤ 1 - q) (by linarith : 0 ≤ 1 + q))
    have h5 := mul_lt_mul_of_pos_left hm2 (show 0 < 1 - q by linarith)
    have h6 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - q) (by linarith : 0 ≤ 1 - q)) hm0
    linarith

/-! ### From nonnegative to all solutions -/

/-- **Lowering the diagonal keeps the solution positive.** Let `M` have a positive quadratic form.
If, at every diagonal raised by `e ≥ 0`, a nonnegative solution of `(M + e) x = 1` is positive,
then the solution of `M x = 1` is positive. -/
theorem pos_of_forall_nonneg_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ i, x i * (M *ᵥ x) i)
    (H : ∀ e : ℝ, 0 ≤ e → ∀ x : Fin n → ℝ, (M + e • 1) *ᵥ x = 1 → (∀ i, 0 ≤ x i) → ∀ i, 0 < x i)
    {x : Fin n → ℝ} (hx : M *ᵥ x = 1) (i : Fin n) : 0 < x i := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ s • M + (1 - s) • 1
  have hB (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsUnit (B s).det := by
    refine isUnit_det_of_forall_quadForm_pos fun y hy ↦ ?_
    have h1 : ∑ i, y i * (B s *ᵥ y) i = s * ∑ i, y i * (M *ᵥ y) i + (1 - s) * ∑ i, y i ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [B, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 := hM y hy
    have h3 : 0 < ∑ i, y i ^ 2 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
      exact sum_pos' (fun j _ ↦ sq_nonneg _)
        ⟨j, mem_univ j, (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 hj)⟩
    rw [h1]
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 h2) (mul_nonneg (by linarith [hs.2]) h3.le)
  have hBc : Continuous B :=
    (continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul
      continuous_const)
  let y : ℝ → Fin n → ℝ := fun s ↦ (B s)⁻¹ *ᵥ 1
  let m : ℝ → ℝ := fun s ↦ univ.inf' hne fun j ↦ y s j
  have hm : ContinuousOn m (Set.Icc 0 1) := ContinuousOn.finset_inf'_apply hne fun j _ s hs ↦
    (ContinuousAt.comp (f := B) (continuousAt_inv_mulVec_one (hB s hs) j)
      hBc.continuousAt).continuousWithinAt
  have hsol (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : B s *ᵥ y s = 1 := mulVec_inv_one (hB s hs)
  have hy0 : y 0 = 1 := by simp [y, B]
  have hy1 : y 1 = x := inv_mulVec_one_eq (hB 1 (by simp)) (by simpa [B] using hx)
  have hm0 : 0 < m 0 := by simp [m, hy0]
  have hm1 : 0 < m 1 := by
    by_contra hcon
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hm ⟨not_lt.1 hcon, hm0.le⟩
    have hspos : 0 < s := hs.1.lt_of_ne fun h ↦ by
      rw [← h] at hs0
      exact hm0.ne' hs0
    have h1 (j : Fin n) : 0 ≤ y s j := hs0.ge.trans (inf'_le _ (mem_univ j))
    obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' hne fun j ↦ y s j
    have h2 : (M + ((1 - s) / s) • 1) *ᵥ (s • y s) = 1 := by
      rw [← hsol s hs, mulVec_smul, ← smul_mulVec, smul_add, smul_smul, mul_div_cancel₀ _ hspos.ne']
    have h3 := H _ (div_nonneg (by linarith [hs.2]) hspos.le) (s • y s) h2
      (fun j ↦ by simpa using mul_nonneg hspos.le (h1 j)) j
    have h4 : y s j = 0 := hj.symm.trans hs0
    rw [Pi.smul_apply, h4, smul_zero] at h3
    exact lt_irrefl _ h3
  have h1 : m 1 ≤ y 1 i := inf'_le _ (mem_univ i)
  rw [← hy1]
  exact hm1.trans_le h1

/-! ### The weighted matrix -/

variable {G : ℝ → ℝ} {t : Fin n → ℝ}

theorem weightedMatrix_add_diag (D e r : ℝ) :
    weightedMatrix G p r (D + e) t = weightedMatrix G p r D t + e • 1 := by
  ext i j
  simp only [weightedMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.one_apply, eq_comm (a := i)]
  split_ifs <;> ring

private theorem rows_of_mulVec (hG : ∀ s, 0 ≤ s → G s = Real.exp (-ρ * s) * g s)
    (ht : StrictMono t) {x : Fin n → ℝ} (hx : weightedMatrix G p 1 (p + E) t *ᵥ x = 1)
    {T X : ℕ → ℝ} (hT : ∀ i : Fin n, T i = t i) (hX : ∀ i : Fin n, X i = x i) :
    Rows g ρ p E T X n := by
  intro i hi
  have h1 := congrFun hx ⟨i, hi⟩
  rw [weightedMatrix_mulVec_apply, Pi.one_apply] at h1
  let f : ℕ → ℝ := fun j ↦ (if j = i then p + E else (if j < i then p else 1) * G |T i - T j|) * X j
  have h2 : ∑ j ∈ range n, f j = 1 := by
    rw [← Fin.sum_univ_eq_sum_range, ← h1]
    refine sum_congr rfl fun j _ ↦ ?_
    have h3 : T i = t ⟨i, hi⟩ := hT ⟨i, hi⟩
    simp only [f, hT, hX, h3, Fin.ext_iff, Fin.lt_def]
  have h3 : ∑ j ∈ range n, f j = ∑ j ∈ range i, f j + (f i + ∑ j ∈ Ico (i + 1) n, f j) := by
    rw [← sum_range_add_sum_Ico _ hi.le, sum_eq_sum_Ico_succ_bot hi]
  have h4 : ∑ j ∈ range i, f j =
      p * ∑ j ∈ range i, Real.exp (-ρ * (T i - T j)) * g (T i - T j) * X j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    have h5 : 0 ≤ T i - T j := by
      have := (ht (show (⟨j, hj'.trans hi⟩ : Fin n) < ⟨i, hi⟩ from hj')).le
      rw [← hT, ← hT] at this
      exact sub_nonneg.2 this
    simp only [f, hj'.ne, hj', ite_true, ite_false, abs_of_nonneg h5, hG _ h5]
    ring
  have h6 : ∑ j ∈ Ico (i + 1) n, f j =
      ∑ j ∈ Ico (i + 1) n, Real.exp (-ρ * (T j - T i)) * g (T j - T i) * X j := by
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
    have h5 : 0 ≤ T j - T i := by
      have := (ht (show (⟨i, hi⟩ : Fin n) < ⟨j, hj2⟩ from hj1)).le
      rw [← hT, ← hT] at this
      exact sub_nonneg.2 this
    have h7 : ¬ j < i := by omega
    have h8 : j ≠ i := by omega
    simp only [f, h7, h8, ite_false, abs_sub_comm (T i), abs_of_nonneg h5, hG _ h5, one_mul]
  have h9 : f i = (p + E) * X i := by simp [f]
  rw [← h2, h3, h4, h6, h9]
  ring

/-- **Positive solutions without convexity.** -/
theorem weightedMatrix_pos (hΓ : PosDefKernel G) (hρ : 0 < ρ) (hp : 1 < p) (hlam : 0 ≤ lam)
    (hlamp : 3 * lam * (p + 3) < (p - 1) * (1 - lam))
    (hG : ∀ s, 0 ≤ s → G s = Real.exp (-ρ * s) * g s)
    (hg : ∀ s h, 0 ≤ s → 0 ≤ h → |g (s + h) - g s| ≤ lam * g 0 * (1 - Real.exp (-ρ * h)))
    {D : ℝ} (hD : p * G 0 ≤ D) (ht : StrictMono t) {x : Fin n → ℝ}
    (hx : weightedMatrix G p 1 D t *ᵥ x = 1) (i : Fin n) : 0 < x i := by
  have ha := hΓ.apply_zero_pos
  have ha' : g 0 = G 0 := by simp [hG 0 le_rfl]
  have hhalf : (p + 1) / 2 * G 0 ≤ D :=
    (mul_le_mul_of_nonneg_right (by linarith) ha.le).trans hD
  refine pos_of_forall_nonneg_pos (fun y hy ↦ sum_mul_weightedMatrix_mulVec_pos_of_quadForm_pos
    (hΓ n t ht.injective) (by linarith) hhalf hy) (fun e he y hy hy0 ↦ ?_) hx i
  replace hy : weightedMatrix G p 1 (D + e) t *ᵥ y = 1 := by
    rw [weightedMatrix_add_diag]
    exact hy
  let T : ℕ → ℝ := fun j ↦ if h : j < n then t ⟨j, h⟩ else 0
  let X : ℕ → ℝ := fun j ↦ if h : j < n then G 0 * y ⟨j, h⟩ else 0
  have hT (j : Fin n) : T j = t j := by simp [T]
  have hX (j : Fin n) : X j = G 0 * y j := by simp [X]
  let E : ℝ := (D + e) / G 0 - p
  have hE : 0 ≤ E := by
    rw [sub_nonneg, le_div_iff₀ ha]
    linarith
  have h1 : weightedMatrix (fun s ↦ G s / G 0) p 1 (p + E) t *ᵥ (fun j ↦ G 0 * y j) = 1 := by
    rw [← hy]
    funext k
    rw [weightedMatrix_mulVec_apply, weightedMatrix_mulVec_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    have h2 : p + E = (D + e) / G 0 := by simp [E]
    rw [h2]
    split_ifs <;> field_simp
  have hrow : Rows (fun s ↦ g s / G 0) ρ p E T X n :=
    rows_of_mulVec (fun s hs ↦ by rw [hG s hs, mul_div_assoc]) ht h1 hT hX
  intro j
  have h3 : 0 < X j := by
    refine pos_of_rows hρ hp hE hlam hlamp (by rw [ha', div_self ha.ne']) (fun s h hs hh ↦ ?_)
      (fun k l hkl hl ↦ ?_) (fun k hk ↦ ?_) hrow j.2
    · have h4 := hg s h hs hh
      rw [← sub_div, abs_div, abs_of_pos ha, div_le_iff₀ ha, ← ha']
      linarith
    · simpa [T, hl, hkl.trans hl] using
        ht (show (⟨k, hkl.trans hl⟩ : Fin n) < ⟨l, hl⟩ from hkl)
    · simpa [X, hk] using mul_nonneg ha.le (hy0 ⟨k, hk⟩)
  rw [hX] at h3
  exact pos_of_mul_pos_right h3 ha.le

end MathFinLib.NearExponential

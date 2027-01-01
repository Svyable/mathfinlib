/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Probability.Analysis.ConvexDecayKernel
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Kernels flat at zero: minimal quadratic forms with negative weights

Let `G` be a strictly positive definite kernel on `[0, ∞)` and let `t` be finitely many dates.
The matrix with diagonal `D` and entries `G |tᵢ - tⱼ|`, weighted by `p` for the earlier and by `r`
for the later dates, is `weightedMatrix G p r D t`. This module asks when the solution of `M x = 1`
can have a negative entry.

Solving for `m` dates close together gives weights in geometric progression, and the group acts on
the rest of the grid like one date with a smaller diagonal entry. That entry decreases to the
critical value `p G 0` as `m` grows (`weightedMatrix_cluster_mulVec`, for `r ≤ p`). So a negative
entry on any grid at the critical diagonal gives one, on a finer grid, at every larger diagonal
(`HasNegativeEntry.of_le`).

If `G` is nonnegative, nonincreasing, not constant and has right derivative `0` at `0`, like the
Gaussian kernel, three dates already have a negative entry at the critical diagonal: the kernel
falls much more slowly over a short first gap than over a later one (`exists_faster_decay`,
`hasNegativeEntry_three_dates`). So no diagonal, however large, keeps the solution nonnegative on
all grids (`hasNegativeEntry_of_flat`). Convex kernels are the opposite case: there the minimizers
of the quadratic form have nonnegative weights (`ConvexDecay.exists_weights_isMinOn_iff`).

## Main definitions

* `PosDefKernel`: the quadratic form at distinct dates is positive.
* `weightedMatrix`: different weights for earlier and later dates.
* `HasNegativeEntry`: the solution of `M x = 1` has a negative entry on some finite grid.

## Main results

* `HasNegativeEntry.of_le`: the critical diagonal decides for every larger one.
* `hasNegativeEntry_of_flat`: a kernel flat at zero leaves a negative entry at every diagonal.
* `isMinOn_quadForm_add_sq_iff`: the least quadratic form at a prescribed sum, at fixed dates.
* `exists_neg_weight_isMinOn_iff`: for every `σ ≥ 0` there are dates at which the only minimizer of
  `∑ᵢ ∑ⱼ zᵢ zⱼ G |tᵢ - tⱼ| + σ ∑ᵢ zᵢ²` at a prescribed sum has a negative weight.
* `posDefKernel_gaussian`: the Gaussian kernel is positive definite.

## What is not proved

The grids found here have dates close together. `FlatDecayFineGrid` treats all fine grids.

## References

* [Deep and Rachev, *The critical transaction cost in market impact games: a proof for convex decay
  kernels, and counterexamples*][DeepRachev2026], Theorem 2.1 and Question 4.3
* [Alfonsi, Schied and Slynko, *Order book resilience, price manipulation, and the positive
  portfolio problem*][AlfonsiSchiedSlynko2012], §2

## Tags

positive definite kernel, quadratic form, Gaussian kernel, negative weights, JEL C61, MSC 42A82,
MSC 90C20
-/

@[expose] public section

namespace MathFinLib.FlatDecay

open Finset Matrix Filter Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} {G : ℝ → ℝ} {p r D : ℝ}

/-! ### Positive definite kernels -/

/-- The kernel `G` is strictly positive definite: its quadratic form at distinct dates is positive.
-/
def PosDefKernel (G : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → ∀ x : Fin n → ℝ, x ≠ 0 →
    0 < ∑ i, ∑ j, x i * x j * G |t i - t j|

/-- The quadratic form of a positive definite kernel is nonnegative also when dates repeat. -/
theorem PosDefKernel.quadForm_nonneg {κ : Type*} [Fintype κ] (h : PosDefKernel G) (t x : κ → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * G |t i - t j| := by
  classical
  let s := univ.image t
  let e : s ≃ Fin s.card := s.equivFin
  let u : Fin s.card → ℝ := fun k ↦ (e.symm k : ℝ)
  have hu : Function.Injective u := Subtype.val_injective.comp e.symm.injective
  let f : κ → Fin s.card := fun i ↦ e ⟨t i, mem_image_of_mem t (mem_univ i)⟩
  have hf (i : κ) : u (f i) = t i := by simp [u, f]
  let y : Fin s.card → ℝ := fun a ↦ ∑ i, if f i = a then x i else 0
  have hy (H : Fin s.card → ℝ) : ∑ a, y a * H a = ∑ i, x i * H (f i) := by
    simp only [y, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ by rw [sum_ite_eq]; simp
  have key : 0 ≤ ∑ a, ∑ b, y a * y b * G |u a - u b| := by
    rcases eq_or_ne y 0 with h0 | h0
    · simp [h0]
    · exact (h _ u hu y h0).le
  have hsum : ∑ a, ∑ b, y a * y b * G |u a - u b| = ∑ i, ∑ j, x i * x j * G |t i - t j| := by
    calc ∑ a, ∑ b, y a * y b * G |u a - u b|
        = ∑ a, y a * ∑ b, y b * G |u a - u b| := by
          simp only [mul_sum, mul_assoc]
      _ = ∑ i, x i * ∑ b, y b * G |u (f i) - u b| :=
          hy fun a ↦ ∑ b, y b * G |u a - u b|
      _ = ∑ i, x i * ∑ j, x j * G |u (f i) - u (f j)| :=
          sum_congr rfl fun i _ ↦ by rw [hy fun b ↦ G |u (f i) - u b|]
      _ = ∑ i, ∑ j, x i * x j * G |t i - t j| := by
          simp only [hf, mul_sum, mul_assoc]
  exact hsum ▸ key

/-! ### The weighted matrix -/

/-- The matrix with diagonal `D` and entries `G |tᵢ - tⱼ|` weighted by `p` for the earlier dates
`j < i` and by `r` for the later ones. -/
noncomputable def weightedMatrix (G : ℝ → ℝ) (p r D : ℝ) (t : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if j = i then D else (if j < i then p else r) * G |t i - t j|

theorem weightedMatrix_mulVec_apply (t x : ι → ℝ) (i : ι) :
    (weightedMatrix G p r D t *ᵥ x) i =
      ∑ j, (if j = i then D else (if j < i then p else r) * G |t i - t j|) * x j := rfl

/-- The quadratic form of the weighted matrix sees only the mean weight `(p + r) / 2`. -/
theorem sum_mul_weightedMatrix_mulVec (t x : ι → ℝ) :
    ∑ i, x i * (weightedMatrix G p r D t *ᵥ x) i =
      (p + r) / 2 * ∑ i, ∑ j, x i * x j * G |t i - t j| +
        (D - (p + r) / 2 * G 0) * ∑ i, x i ^ 2 := by
  let f : ι → ι → ℝ := fun i j ↦
    x i * ((if j = i then D else (if j < i then p else r) * G |t i - t j|) * x j)
  have h1 : ∑ i, x i * (weightedMatrix G p r D t *ᵥ x) i = ∑ i, ∑ j, f i j := by
    simp only [weightedMatrix_mulVec_apply, mul_sum, f]
  have h2 : ∑ i, ∑ j, f i j = ∑ i, ∑ j, f j i := sum_comm
  have h3 (i j : ι) : f i j + f j i = (p + r) * (x i * x j * G |t i - t j|) +
      if j = i then (2 * D - (p + r) * G 0) * x i ^ 2 else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [f, ite_eq_right h.ne, ite_eq_right h.ne', ite_eq_left h,
        ite_eq_right h.not_gt, abs_sub_comm (t j)]
      ring
    · simp only [f, ite_true, sub_self, abs_zero]
      ring
    · simp only [f, ite_eq_right h.ne, ite_eq_right h.ne', ite_eq_left h,
        ite_eq_right h.not_gt, abs_sub_comm (t j)]
      ring
  have h4 : ∑ i, ∑ j, f i j + ∑ i, ∑ j, f j i =
      (p + r) * ∑ i, ∑ j, x i * x j * G |t i - t j| +
        (2 * D - (p + r) * G 0) * ∑ i, x i ^ 2 := by
    simp only [← sum_add_distrib, h3]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, mul_sum]
  rw [h1]
  linarith

/-- A matrix, symmetric or not, whose quadratic form is positive is invertible. -/
theorem isUnit_det_of_forall_quadForm_pos {M : Matrix ι ι ℝ}
    (h : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, x i * (M *ᵥ x) i) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hMx⟩ := exists_mulVec_eq_zero_iff.2 h0
  have := h x hx
  simp [hMx] at this

theorem PosDefKernel.apply_zero_pos (hΓ : PosDefKernel G) : 0 < G 0 := by
  simpa using hΓ 1 (fun _ ↦ 0) (Function.injective_of_subsingleton _) 1 one_ne_zero

theorem sum_mul_weightedMatrix_mulVec_pos (h : PosDefKernel G) (hpr : 0 ≤ p + r)
    (hD : (p + r) / 2 * G 0 < D) (t : ι → ℝ) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, x i * (weightedMatrix G p r D t *ᵥ x) i := by
  rw [sum_mul_weightedMatrix_mulVec]
  have h1 := h.quadForm_nonneg t x
  have h2 : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, mem_univ i,
      (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 hi)⟩
  have h3 : 0 < (D - (p + r) / 2 * G 0) * ∑ i, x i ^ 2 := mul_pos (sub_pos.2 hD) h2
  have h4 : 0 ≤ (p + r) / 2 * ∑ i, ∑ j, x i * x j * G |t i - t j| :=
    mul_nonneg (by linarith) h1
  linarith

theorem isUnit_det_weightedMatrix (h : PosDefKernel G) (hpr : 0 ≤ p + r)
    (hD : (p + r) / 2 * G 0 < D) (t : ι → ℝ) : IsUnit (weightedMatrix G p r D t).det :=
  isUnit_det_of_forall_quadForm_pos fun _ hx ↦ sum_mul_weightedMatrix_mulVec_pos h hpr hD t hx

/-- At dates with a positive definite form the mean weight of the diagonal is allowed too. -/
theorem sum_mul_weightedMatrix_mulVec_pos_of_quadForm_pos {t : Fin n → ℝ}
    (hΓ : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * x j * G |t i - t j|)
    (hpr : 0 < p + r) (hD : (p + r) / 2 * G 0 ≤ D)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, x i * (weightedMatrix G p r D t *ᵥ x) i := by
  rw [sum_mul_weightedMatrix_mulVec]
  have h1 := hΓ x hx
  have h2 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have h3 : 0 ≤ (D - (p + r) / 2 * G 0) * ∑ i, x i ^ 2 := mul_nonneg (sub_nonneg.2 hD) h2
  have h4 : 0 < (p + r) / 2 * ∑ i, ∑ j, x i * x j * G |t i - t j| := mul_pos (by linarith) h1
  linarith

theorem isUnit_det_weightedMatrix_of_quadForm_pos {t : Fin n → ℝ}
    (hΓ : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * x j * G |t i - t j|)
    (hpr : 0 < p + r) (hD : (p + r) / 2 * G 0 ≤ D) :
    IsUnit (weightedMatrix G p r D t).det :=
  isUnit_det_of_forall_quadForm_pos fun _ hx ↦
    sum_mul_weightedMatrix_mulVec_pos_of_quadForm_pos hΓ hpr hD hx

theorem mulVec_inv_one {M : Matrix ι ι ℝ} (hM : IsUnit M.det) :
    M *ᵥ (M⁻¹ *ᵥ 1) = (1 : ι → ℝ) := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]

theorem inv_mulVec_one_eq {M : Matrix ι ι ℝ} (hM : IsUnit M.det) {x : ι → ℝ}
    (hx : M *ᵥ x = 1) : M⁻¹ *ᵥ (1 : ι → ℝ) = x := by
  rw [← hx, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]

/-- At an invertible matrix the solution of `M x = 1` depends continuously on the matrix. -/
theorem continuousAt_inv_mulVec_one {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (i : ι) :
    ContinuousAt (fun A : Matrix ι ι ℝ ↦ (A⁻¹ *ᵥ (1 : ι → ℝ)) i) M := by
  have h : (fun A : Matrix ι ι ℝ ↦ (A⁻¹ *ᵥ (1 : ι → ℝ)) i) =
      fun A ↦ (A.det)⁻¹ * (A.adjugate *ᵥ (1 : ι → ℝ)) i := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [h]
  have h1 : Continuous fun A : Matrix ι ι ℝ ↦ A.det := continuous_id.matrix_det
  have h2 : Continuous fun A : Matrix ι ι ℝ ↦ (A.adjugate *ᵥ (1 : ι → ℝ)) i :=
    (continuous_apply i).comp (continuous_id.matrix_adjugate.matrix_mulVec continuous_const)
  exact (h1.continuousAt.inv₀ hM.ne_zero).mul h2.continuousAt

/-! ### Grids with a negative entry -/

/-- On some finite grid of dates the solution of `M x = 1`, for the weighted matrix `M`, has a
negative entry. -/
def HasNegativeEntry (G : ℝ → ℝ) (p r D : ℝ) : Prop :=
  ∃ (n : ℕ) (t : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧
    ∃ x : Fin n → ℝ, weightedMatrix G p r D t *ᵥ x = 1 ∧ ∃ i, x i < 0

private theorem hasNegativeEntry_of_index {t x : ι → ℝ} (ht : StrictMono t) (h0 : ∀ i, 0 ≤ t i)
    (hx : weightedMatrix G p r D t *ᵥ x = 1) {i : ι} (hi : x i < 0) :
    HasNegativeEntry G p r D := by
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  refine ⟨_, t ∘ e, ht.comp e.strictMono, fun k ↦ h0 _, x ∘ e, ?_, e.symm i, by simpa using hi⟩
  ext k
  have h := congrFun hx (e k)
  rw [weightedMatrix_mulVec_apply] at h ⊢
  rw [Pi.one_apply] at h ⊢
  rw [← h, ← e.toEquiv.sum_comp]
  refine sum_congr rfl fun l _ ↦ ?_
  simp [e.injective.eq_iff]

/-- Reading the dates backwards exchanges the weights of earlier and later dates. -/
theorem HasNegativeEntry.reverse (H : HasNegativeEntry G p r D) : HasNegativeEntry G r p D := by
  obtain ⟨n, t, ht, h0, x, hx, i, hi⟩ := H
  refine ⟨n, fun k ↦ ∑ l, t l - t k.rev, fun a b hab ↦ ?_, fun k ↦ ?_, x ∘ Fin.rev, ?_, i.rev, ?_⟩
  · exact sub_lt_sub_left (ht (Fin.rev_lt_rev.2 hab)) _
  · exact sub_nonneg.2 (single_le_sum (fun l _ ↦ h0 l) (mem_univ _))
  · ext k
    have h := congrFun hx k.rev
    rw [weightedMatrix_mulVec_apply] at h ⊢
    rw [Pi.one_apply] at h ⊢
    rw [← h]
    refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm _)
    refine sum_congr rfl fun l _ ↦ ?_
    have h1 : ∑ l, t l - t k.rev - (∑ l, t l - t l.rev) = -(t k.rev - t l.rev) := by ring
    have h2 : l.rev = k.rev ↔ l = k := Fin.rev_inj
    simp only [Fin.revPerm_apply, Function.comp_apply, h1, abs_neg, h2, Fin.rev_lt_rev]
    rcases lt_trichotomy l k with h3 | rfl | h3
    · simp only [ite_eq_right h3.ne, ite_eq_left h3, ite_eq_right h3.not_gt]
    · simp only [ite_true]
    · simp only [ite_eq_right h3.ne', ite_eq_left h3, ite_eq_right h3.not_gt]
  · simpa using hi

/-- Trades `qˡ` at `m` simultaneous dates act on each of these dates in the same way. -/
theorem sum_cluster (a : ℝ) {q : ℝ} (hq : q * (D - r * a) = D - p * a) {m k : ℕ}
    (hk : k < m) :
    ∑ l ∈ range m, (if l = k then D else (if l < k then p else r) * a) * q ^ l =
      D - r * a + r * a * ∑ l ∈ range m, q ^ l := by
  let H : ℕ → ℝ := fun l ↦ if l ≤ k then -((D - r * a) * q ^ l) else 0
  have hH (l : ℕ) : (if l = k then D else (if l < k then p else r) * a) * q ^ l =
      (H (l + 1) - H l) + r * a * q ^ l := by
    rcases lt_trichotomy l k with h | rfl | h
    · simp only [H, ite_eq_right h.ne, ite_eq_left h, ite_eq_left h.le,
        ite_eq_left (Nat.succ_le_of_lt h)]
      linear_combination q ^ l * hq
    · simp only [H, ite_true, le_refl, ite_eq_right (Nat.not_succ_le_self _)]
      ring
    · simp only [H, ite_eq_right h.ne', ite_eq_right h.not_gt, ite_eq_right (not_le.2 h),
        ite_eq_right (not_le.2 (h.trans (Nat.lt_succ_self _)))]
      ring
  rw [sum_congr rfl fun l _ ↦ hH l, sum_add_distrib, sum_range_sub, ← mul_sum]
  simp only [H, ite_eq_right (not_le.2 hk), Nat.zero_le, ite_true, pow_zero]
  ring

/-- **Clustering dates lowers the diagonal.** Let `Q = 1 + q + ⋯ + qᵐ⁻¹`. A solution on a grid `s`
with the diagonal `r G 0 + (D - r G 0) / Q`, split in the proportions `1, q, …, qᵐ⁻¹` over `m`
simultaneous dates at each point, solves the equations with the diagonal `D`. -/
theorem weightedMatrix_cluster_mulVec {N m : ℕ} (s : Fin N → ℝ) {q D' : ℝ}
    (hq : q * (D - r * G 0) = D - p * G 0) (hQ : ∑ l ∈ range m, q ^ l ≠ 0)
    (hD' : D' = r * G 0 + (D - r * G 0) * (∑ l ∈ range m, q ^ l)⁻¹) {y : Fin N → ℝ}
    (hy : weightedMatrix G p r D' s *ᵥ y = 1) :
    weightedMatrix G p r D (fun z : Fin N ×ₗ Fin m ↦ s (ofLex z).1) *ᵥ
      (fun z ↦ y (ofLex z).1 * (q ^ ((ofLex z).2 : ℕ) * (∑ l ∈ range m, q ^ l)⁻¹)) = 1 := by
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = ∑ l ∈ range m, q ^ l := ⟨_, rfl⟩
  rw [← hQd] at hQ hD' ⊢
  funext z
  obtain ⟨⟨i, k⟩, rfl⟩ := toLex.surjective z
  have row := congrFun hy i
  rw [weightedMatrix_mulVec_apply] at row
  rw [Pi.one_apply] at row
  rw [Pi.one_apply, weightedMatrix_mulVec_apply, ← toLex.sum_comp, Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) row
  rcases eq_or_ne j i with rfl | hji
  · have hS := sum_cluster (G 0) hq k.isLt
    rw [← hQd, ← Fin.sum_univ_eq_sum_range (fun l ↦
      (if l = (k : ℕ) then D else (if l < (k : ℕ) then p else r) * G 0) * q ^ l)] at hS
    have hterm (l : Fin m) :
        (if toLex (j, l) = toLex (j, k) then D else
          (if toLex (j, l) < toLex (j, k) then p else r) *
            G |s (ofLex (toLex (j, k))).1 - s (ofLex (toLex (j, l))).1|) *
          (y (ofLex (toLex (j, l))).1 * (q ^ ((ofLex (toLex (j, l))).2 : ℕ) * Q⁻¹)) =
        y j * Q⁻¹ *
          ((if (l : ℕ) = (k : ℕ) then D else (if (l : ℕ) < (k : ℕ) then p else r) * G 0) *
            q ^ (l : ℕ)) := by
      have h1 : toLex (j, l) = toLex (j, k) ↔ (l : ℕ) = k := by
        simp [Fin.ext_iff]
      have h2 : toLex (j, l) < toLex (j, k) ↔ (l : ℕ) < k := by
        simp [Prod.Lex.toLex_lt_toLex]
      simp only [h1, h2, ofLex_toLex, sub_self, abs_zero]
      ring
    rw [sum_congr rfl fun l _ ↦ hterm l, ← mul_sum, hS, ite_eq_left rfl, hD']
    field_simp
    ring
  · have hterm (l : Fin m) :
        (if toLex (j, l) = toLex (i, k) then D else
          (if toLex (j, l) < toLex (i, k) then p else r) *
            G |s (ofLex (toLex (i, k))).1 - s (ofLex (toLex (j, l))).1|) *
          (y (ofLex (toLex (j, l))).1 * (q ^ ((ofLex (toLex (j, l))).2 : ℕ) * Q⁻¹)) =
        (if j < i then p else r) * G |s i - s j| * y j * Q⁻¹ * q ^ (l : ℕ) := by
      have h1 : toLex (j, l) ≠ toLex (i, k) := by
        simp [hji]
      have h2 : toLex (j, l) < toLex (i, k) ↔ j < i := by
        simp [Prod.Lex.toLex_lt_toLex, hji]
      simp only [h1, h2, ofLex_toLex, ite_false]
      ring
    rw [sum_congr rfl fun l _ ↦ hterm l, ← mul_sum,
      Fin.sum_univ_eq_sum_range (fun l ↦ q ^ l), ← hQd, mul_assoc, inv_mul_cancel₀ hQ, mul_one,
      ite_eq_right hji]

omit [Fintype ι] in
private theorem continuous_weightedMatrix_times (hG : Continuous fun u ↦ G |u|) {τ : ℝ → ι → ℝ}
    (hτ : ∀ i, Continuous fun ε ↦ τ ε i) :
    Continuous fun ε ↦ weightedMatrix G p r D (τ ε) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [weightedMatrix, of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (hG.comp ((hτ i).sub (hτ j)))
  · exact continuous_const.mul (hG.comp ((hτ i).sub (hτ j)))

omit [Fintype ι] in
private theorem continuous_weightedMatrix_diag (t : ι → ℝ) :
    Continuous fun D ↦ weightedMatrix G p r D t := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [weightedMatrix, of_apply]
  split_ifs
  exacts [continuous_id, continuous_const, continuous_const]

/-- **The critical diagonal decides.** A negative entry on any grid at the diagonal `p G 0` gives
one, on a finer grid, at every larger diagonal. -/
theorem HasNegativeEntry.of_le (H : HasNegativeEntry G p r (p * G 0))
    (hΓ : PosDefKernel G)
    (hG : ContinuousOn G (Set.Ici 0)) (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 0 < p)
    (hD : p * G 0 ≤ D) : HasNegativeEntry G p r D := by
  rcases hD.eq_or_lt with rfl | hD
  · exact H
  obtain ⟨N, s, hs, hs0, x, hx, i₀, hi₀⟩ := H
  have h := hΓ
  have ha := hΓ.apply_zero_pos
  have hra : r * G 0 ≤ p * G 0 := mul_le_mul_of_nonneg_right hrp ha.le
  have hden : 0 < D - r * G 0 := by linarith
  have hhalf : (p + r) / 2 * G 0 ≤ p * G 0 := mul_le_mul_of_nonneg_right (by linarith) ha.le
  have hpr : 0 < p + r := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = (D - p * G 0) / (D - r * G 0) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ div_pos (by linarith) hden
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hden]; linarith
  have hqD : q * (D - r * G 0) = D - p * G 0 := by rw [hq, div_mul_cancel₀ _ hden.ne']
  let Q : ℕ → ℝ := fun m ↦ ∑ l ∈ range m, q ^ l
  have hQ : Tendsto (fun m ↦ (Q m)⁻¹) atTop (𝓝 (1 - q)) := by
    rcases hq1.eq_or_lt with h1 | h1
    · simpa [Q, h1] using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    · have h2 := (hasSum_geometric_of_lt_one hq0.le h1).tendsto_sum_nat.inv₀
        (inv_ne_zero (sub_pos.2 h1).ne')
      rwa [inv_inv] at h2
  let d : ℕ → ℝ := fun m ↦ r * G 0 + (D - r * G 0) * (Q m)⁻¹
  have hd : Tendsto d atTop (𝓝 (p * G 0)) := by
    have h1 := (hQ.const_mul (D - r * G 0)).const_add (r * G 0)
    have h2 : r * G 0 + (D - r * G 0) * (1 - q) = p * G 0 := by linear_combination -hqD
    rwa [h2] at h1
  have hdet₀ := isUnit_det_weightedMatrix_of_quadForm_pos (hΓ N s hs.injective) hpr hhalf
  have hcont : ContinuousAt (fun D ↦ ((weightedMatrix G p r D s)⁻¹ *ᵥ (1 : Fin N → ℝ)) i₀)
      (p * G 0) :=
    ContinuousAt.comp (f := fun D ↦ weightedMatrix G p r D s)
      (continuousAt_inv_mulVec_one hdet₀ i₀) (continuous_weightedMatrix_diag s).continuousAt
  have hneg : ∀ᶠ m in atTop,
      ((weightedMatrix G p r (d m) s)⁻¹ *ᵥ (1 : Fin N → ℝ)) i₀ < 0 :=
    (hcont.tendsto.comp hd).eventually_lt_const (by rw [inv_mulVec_one_eq hdet₀ hx]; exact hi₀)
  obtain ⟨m, hm, hm1⟩ := (hneg.and (eventually_ge_atTop 1)).exists
  have hQ0 : 0 < Q m := sum_pos (fun l _ ↦ pow_pos hq0 l) (nonempty_range_iff.2 (by omega))
  have hdge : p * G 0 ≤ d m := by
    have h1 : (1 - q) * Q m ≤ 1 := by
      have h2 : (1 - q) * Q m = 1 - q ^ m := mul_neg_geom_sum q m
      rw [h2]
      linarith [pow_pos hq0 m]
    have h3 : 1 - q ≤ (Q m)⁻¹ := by rwa [← one_div, le_div_iff₀ hQ0]
    have h4 := mul_le_mul_of_nonneg_left h3 hden.le
    simp only [d]
    linarith
  have hy := mulVec_inv_one
    (isUnit_det_weightedMatrix_of_quadForm_pos (hΓ N s hs.injective) hpr (hhalf.trans hdge))
  have hX := weightedMatrix_cluster_mulVec s hqD hQ0.ne' rfl hy
  have hdetB := isUnit_det_weightedMatrix h hpr.le (hhalf.trans_lt hD)
    (fun z : Fin N ×ₗ Fin m ↦ s (ofLex z).1)
  let τ : ℝ → Fin N ×ₗ Fin m → ℝ := fun ε z ↦ s (ofLex z).1 + ε * ((ofLex z).2 : ℕ)
  have hτc (z : Fin N ×ₗ Fin m) : Continuous fun ε ↦ τ ε z :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hτ0 : τ 0 = fun z ↦ s (ofLex z).1 := by funext z; simp [τ]
  let z₀ : Fin N ×ₗ Fin m := toLex (i₀, ⟨0, hm1⟩)
  have hgc : ContinuousAt
      (fun ε ↦ ((weightedMatrix G p r D (τ ε))⁻¹ *ᵥ (1 : Fin N ×ₗ Fin m → ℝ)) z₀) 0 := by
    refine ContinuousAt.comp (f := fun ε ↦ weightedMatrix G p r D (τ ε))
      (continuousAt_inv_mulVec_one ?_ z₀)
      (continuous_weightedMatrix_times (hG.comp_continuous continuous_abs abs_nonneg)
        hτc).continuousAt
    rw [hτ0]
    exact hdetB
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((weightedMatrix G p r D (τ ε))⁻¹ *ᵥ (1 : Fin N ×ₗ Fin m → ℝ)) z₀ < 0 := by
    refine (hgc.tendsto.eventually_lt_const ?_).filter_mono nhdsWithin_le_nhds
    rw [hτ0, inv_mulVec_one_eq hdetB hX]
    simp only [z₀, ofLex_toLex, pow_zero, one_mul]
    exact mul_neg_of_neg_of_pos hm (inv_pos.2 hQ0)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), StrictMono (τ ε) := by
    have hpair (z z' : Fin N ×ₗ Fin m) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z < z' → τ ε z < τ ε z' := by
      by_cases hz : z < z'
      swap
      · exact Eventually.of_forall fun ε hz' ↦ absurd hz' hz
      rcases Prod.Lex.lt_iff.1 hz with h3 | ⟨h3, h4⟩
      · have h5 : τ 0 z < τ 0 z' := by rw [hτ0]; exact hs h3
        exact (((hτc z).continuousAt.eventually_lt (hτc z').continuousAt h5).filter_mono
          nhdsWithin_le_nhds).mono fun ε hε _ ↦ hε
      · filter_upwards [self_mem_nhdsWithin] with ε hε _
        have h5 : (((ofLex z).2 : ℕ) : ℝ) < ((ofLex z').2 : ℕ) := by exact_mod_cast h4
        have h6 := mul_lt_mul_of_pos_left h5 (show (0 : ℝ) < ε from hε)
        simp only [τ, h3]
        linarith
    filter_upwards [eventually_all.2 fun z ↦ eventually_all.2 (hpair z)] with ε hε z z' hz
    exact hε z z' hz
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact hasNegativeEntry_of_index h2
    (fun z ↦ add_nonneg (hs0 _) (mul_nonneg (le_of_lt h3) (Nat.cast_nonneg _)))
    (mulVec_inv_one (isUnit_det_weightedMatrix h hpr.le (hhalf.trans_lt hD) (τ ε))) h1

/-- Below the critical diagonal two dates close together suffice. -/
theorem hasNegativeEntry_of_lt (hG : ContinuousOn G (Set.Ici 0)) (ha : 0 < G 0) (hr : 0 ≤ r)
    (hrp : r ≤ p) (hD₀ : (p + r) / 2 * G 0 ≤ D) (hD : D < p * G 0) :
    HasNegativeEntry G p r D := by
  have hc : Continuous fun u ↦ G |u| := hG.comp_continuous continuous_abs abs_nonneg
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), D < p * G |ε| :=
    (hc.const_mul p).continuousAt.eventually_const_lt (by simpa using hD)
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), p * r * G |ε| ^ 2 < D ^ 2 := by
    have h3 : ((p + r) / 2 * G 0) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) ha.le) hD₀ 2
    have hpr : 0 < p - r := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (by linarith : p ≤ (p + r) / 2) ha.le
      linarith
    have h4 : 0 < ((p - r) / 2 * G 0) ^ 2 := pow_pos (mul_pos (by linarith) ha) 2
    have h5 : Continuous fun ε : ℝ ↦ p * r * G |ε| ^ 2 := continuous_const.mul (hc.pow 2)
    refine h5.continuousAt.eventually_lt_const ?_
    change p * r * G |0| ^ 2 < D ^ 2
    rw [abs_zero]
    nlinarith
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hε : 0 < ε := hε
  have hK : 0 < D ^ 2 - p * r * G |ε| ^ 2 := by linarith
  refine ⟨2, ![0, ε], ?_, ?_, ![(D - r * G |ε|) / (D ^ 2 - p * r * G |ε| ^ 2),
    (D - p * G |ε|) / (D ^ 2 - p * r * G |ε| ^ 2)], ?_, 1, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp [hε.le]
  · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [weightedMatrix_mulVec_apply, Fin.sum_univ_two]
      have h3 : D * ((D - r * G |ε|) / (D ^ 2 - p * r * G |ε| ^ 2)) +
          r * G |ε| * ((D - p * G |ε|) / (D ^ 2 - p * r * G |ε| ^ 2)) = 1 := by
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hK.ne']
        ring
      simpa using h3
    · rw [weightedMatrix_mulVec_apply, Fin.sum_univ_two]
      have h3 : p * G |ε| * ((D - r * G |ε|) / (D ^ 2 - p * r * G |ε| ^ 2)) +
          D * ((D - p * G |ε|) / (D ^ 2 - p * r * G |ε| ^ 2)) = 1 := by
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hK.ne']
        ring
      simpa using h3
  · exact div_neg_of_neg_of_pos (by linarith) hK

/-- **Three dates at the critical diagonal.** If the kernel falls slowly over a first short time
`u` and, after a time `w`, much faster over another `u`, the grid `0, u, u + w` has a negative
entry. -/
theorem hasNegativeEntry_three_dates
    (hΓ : PosDefKernel G)
    (hG₀ : ∀ s, 0 ≤ s → 0 ≤ G s) (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 0 < p) {u w : ℝ} (hu : 0 < u)
    (hw : 0 < w) (huG : G u ≤ G 0) (hwG : G (u + w) ≤ G w)
    (hlt : p * G 0 * (G 0 - G u) < r * (G w - G (u + w)) * (G u - G w)) :
    HasNegativeEntry G p r (p * G 0) := by
  have ha := hΓ.apply_zero_pos
  have hra : r * G 0 ≤ p * G 0 := mul_le_mul_of_nonneg_right hrp ha.le
  have ht : StrictMono ![0, u, u + w] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    linarith
  have hx := mulVec_inv_one (isUnit_det_weightedMatrix_of_quadForm_pos (hΓ 3 _ ht.injective)
    (by linarith : 0 < p + r) (mul_le_mul_of_nonneg_right (by linarith) ha.le :
      (p + r) / 2 * G 0 ≤ p * G 0))
  set x := (weightedMatrix G p r (p * G 0) ![0, u, u + w])⁻¹ *ᵥ (1 : Fin 3 → ℝ)
  have ht0 : ∀ i, 0 ≤ ![0, u, u + w] i := by
    intro i
    fin_cases i <;> simp <;> linarith
  by_contra hno
  have hx0 (i : Fin 3) : 0 ≤ x i := by
    by_contra hi
    exact hno ⟨3, _, ht, ht0, x, hx, i, not_le.1 hi⟩
  have hau : |u + w| = u + w := abs_of_pos (by linarith)
  have hau' : |-w + -u| = u + w := by rw [← hau, ← abs_neg (u + w)]; congr 1; ring
  have e0 : p * G 0 * x 0 + r * G u * x 1 + r * G (u + w) * x 2 = 1 := by
    have := congrFun hx 0
    rw [weightedMatrix_mulVec_apply, Fin.sum_univ_three] at this
    simpa [abs_of_pos hu, hau'] using this
  have e1 : p * G u * x 0 + p * G 0 * x 1 + r * G w * x 2 = 1 := by
    have := congrFun hx 1
    rw [weightedMatrix_mulVec_apply, Fin.sum_univ_three] at this
    simpa [abs_of_pos hu, abs_of_pos hw, abs_sub_comm] using this
  have e2 : p * G (u + w) * x 0 + p * G w * x 1 + p * G 0 * x 2 = 1 := by
    have := congrFun hx 2
    rw [weightedMatrix_mulVec_apply, Fin.sum_univ_three] at this
    simpa [abs_of_pos hw, hau] using this
  have hg1 := hG₀ u hu.le
  have hg2 := hG₀ w hw.le
  have hg3 := hG₀ (u + w) (by linarith)
  have hX0 := hx0 0
  have hX1 := hx0 1
  have hX2 := hx0 2
  have hα : 0 ≤ G 0 - G u := sub_nonneg.2 huG
  have hδ : 0 ≤ r * (G w - G (u + w)) := mul_nonneg hr (sub_nonneg.2 hwG)
  have hpa : 0 < p * G 0 := mul_pos hp ha
  have h21 : 0 < G u - G w := by
    by_contra hcon
    have h3 := mul_nonneg hpa.le hα
    have h4 := mul_nonneg hδ (neg_nonneg.2 (not_lt.1 hcon))
    linarith
  have h1 : p * G 0 * x 0 ≤ 1 := by
    have h3 := mul_nonneg (mul_nonneg hr hg1) hX1
    have h4 := mul_nonneg (mul_nonneg hr hg3) hX2
    linarith
  have h2 : 0 ≤ p * (G 0 - G u) * x 0 - r * (G w - G (u + w)) * x 2 := by
    have h3 : (p * G 0 - r * G u) * x 1 =
        p * (G 0 - G u) * x 0 - r * (G w - G (u + w)) * x 2 := by
      linear_combination e1 - e0
    rw [← h3]
    exact mul_nonneg (by linarith [mul_le_mul_of_nonneg_left huG hr]) hX1
  have h5 : G u - G w ≤ G 0 * (p * G 0) * x 2 := by
    have h3 : G 0 * (p * G 0) * x 2 = (G 0 - G w) + p * x 0 * (G u * G w - G 0 * G (u + w)) +
        r * G w ^ 2 * x 2 := by
      linear_combination G 0 * e2 - G w * e1
    have h4 : 0 ≤ r * G w ^ 2 * x 2 := mul_nonneg (mul_nonneg hr (sq_nonneg _)) hX2
    have h6 : 0 ≤ p * x 0 * G 0 * (G w - G (u + w)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp.le hX0) ha.le) (sub_nonneg.2 hwG)
    have h7 : p * x 0 * (G 0 - G u) * G w ≤ p * x 0 * (G 0 - G u) * G 0 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg hp.le hX0) hα)
    have h8 := mul_le_mul_of_nonneg_right h1 hα
    nlinarith
  have h6 : r * (G w - G (u + w)) * (G u - G w) ≤
      r * (G w - G (u + w)) * (G 0 * (p * G 0) * x 2) := mul_le_mul_of_nonneg_left h5 hδ
  have h7 := mul_nonneg (mul_nonneg ha.le hpa.le) h2
  have h8 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hpa.le hα)
  nlinarith

/-! ### Kernels that are flat at zero -/

/-- A continuous nonincreasing kernel with slope zero at `0` that is not constant falls, over some
short time `u` after some `w`, faster than over the first `u`, by any factor. -/
theorem exists_faster_decay {K : ℝ} (hanti : AntitoneOn G (Set.Ici 0))
    (hG : ContinuousOn G (Set.Ici 0)) (hne : ∃ s, 0 < s ∧ G s ≠ G 0)
    (hd : HasDerivWithinAt G 0 (Set.Ici 0) 0) (hK : 0 ≤ K) (hr : 0 < r) :
    ∃ u w, 0 < u ∧ 0 < w ∧
      K * (G 0 - G u) < r * (G w - G (u + w)) * (G u - G w) := by
  obtain ⟨s, hs, hsne⟩ := hne
  have hs0 : G s < G 0 :=
    lt_of_le_of_ne (hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs.le) hs.le) hsne
  obtain ⟨d, hd0⟩ : ∃ d, d = (G 0 - G s) / 2 := ⟨_, rfl⟩
  have hdpos : 0 < d := by rw [hd0]; linarith
  obtain ⟨s₁, ⟨hs₁0, hs₁s⟩, hs₁⟩ := intermediate_value_Icc' hs.le
    (hG.mono Set.Icc_subset_Ici_self) (⟨by linarith, by linarith⟩ : G 0 - d ∈ Set.Icc (G s) (G 0))
  have hs₁pos : 0 < s₁ := lt_of_le_of_ne hs₁0 (by rintro rfl; linarith)
  have hL : 0 < s - s₁ :=
    sub_pos.2 (lt_of_le_of_ne hs₁s (by rintro rfl; linarith))
  set L := s - s₁ with hLdef
  obtain ⟨η, hη⟩ : ∃ η, η = r * d ^ 2 / (4 * L * (K + 1)) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  have hev := (hasDerivWithinAt_iff_isLittleO.1 hd).def (lt_min hηpos (div_pos hdpos hL))
  obtain ⟨ρ, hρ, hρs⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hρ : 0 < ρ := hρ
  obtain ⟨N, hN⟩ := exists_nat_gt (max (L / ρ) 2)
  have hN2 : (2 : ℝ) < N := (le_max_right _ _).trans_lt hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNρ : L / N < ρ := by
    rw [div_lt_iff₀ hN0]
    have := (div_lt_iff₀ hρ).1 ((le_max_left _ _).trans_lt hN)
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = L / N := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hNu : N * u = L := by rw [hu]; field_simp
  have hflat : G 0 - G u ≤ min η (d / L) * u := by
    have h1 := hρs ⟨hu0.le, hu ▸ hNρ⟩
    simp only [Set.mem_ofPred_eq, sub_zero, smul_zero, Real.norm_eq_abs, abs_of_pos hu0] at h1
    linarith [neg_abs_le (G u - G 0)]
  have hflat₁ : G 0 - G u ≤ η * u :=
    hflat.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0.le)
  have hflat₂ : G 0 - G u ≤ d / 2 := by
    have h1 := hflat.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu0.le)
    have h2 : d / L * u = d / N := by rw [hu]; field_simp
    have h3 : d / N ≤ d / 2 := div_le_div_of_nonneg_left hdpos.le (by norm_num) hN2.le
    linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  obtain ⟨k, -, hk⟩ : ∃ k ∈ range N, d / N ≤ G (s₁ + k * u) - G (s₁ + (k + 1 : ℕ) * u) := by
    refine exists_le_of_sum_le (nonempty_range_iff.2 hNpos.ne') ?_
    rw [sum_range_sub' (fun k : ℕ ↦ G (s₁ + k * u)), sum_const, card_range, nsmul_eq_mul, hNu,
      mul_div_cancel₀ _ hN0.ne']
    have : s₁ + L = s := by rw [hLdef]; ring
    rw [this]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  have hw0 : 0 < s₁ + k * u := by positivity
  refine ⟨u, s₁ + k * u, hu0, hw0, ?_⟩
  have huw : u + (s₁ + k * u) = s₁ + (k + 1 : ℕ) * u := by push_cast; ring
  rw [huw]
  have hwle : G (s₁ + k * u) ≤ G 0 - d := by
    rw [← hs₁]
    exact hanti (Set.mem_Ici.2 hs₁0) (Set.mem_Ici.2 hw0.le) (by nlinarith [k.cast_nonneg (α := ℝ)])
  have hdN : d / N = d / L * u := by rw [hu]; field_simp
  have h1 : d / 2 ≤ G u - G (s₁ + k * u) := by linarith
  have h2 : r * (d / L * u) * (d / 2) ≤
      r * (G (s₁ + k * u) - G (s₁ + (k + 1 : ℕ) * u)) * (G u - G (s₁ + k * u)) := by
    have h3 : 0 ≤ d / L * u := by positivity
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hdN ▸ hk) hr.le) h1 (by positivity) ?_
    exact mul_nonneg hr.le (h3.trans (hdN ▸ hk))
  have h3 : K * (G 0 - G u) ≤ K * (η * u) := mul_le_mul_of_nonneg_left hflat₁ hK
  have h4 : K * (η * u) < (K + 1) * (η * u) :=
    mul_lt_mul_of_pos_right (by linarith) (mul_pos hηpos hu0)
  have h5 : (K + 1) * (η * u) = r * (d / L * u) * (d / 2) / 2 := by
    rw [hη]
    field_simp
    ring
  have h6 : 0 < r * (d / L * u) * (d / 2) := by positivity
  linarith

/-- A positive definite kernel that is continuous at `0` is continuous on `[0, ∞)`. -/
theorem PosDefKernel.continuousOn (h : PosDefKernel G) (ha : 0 < G 0)
    (h0 : ContinuousWithinAt G (Set.Ici 0) 0) : ContinuousOn G (Set.Ici 0) := by
  have key (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      (G s - G t) ^ 2 ≤ 2 * G 0 * (G 0 - G |s - t|) := by
    have h1 := h.quadForm_nonneg ![0, s, t] ![-(G s - G t), G 0, -G 0]
    simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, Matrix.cons_val, sub_self, abs_zero,
      zero_sub, sub_zero, abs_neg, abs_of_nonneg hs, abs_of_nonneg ht, abs_sub_comm t s] at h1
    have h2 : 0 ≤ G 0 * (2 * G 0 * (G 0 - G |s - t|) - (G s - G t) ^ 2) := by
      nlinarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 ha)
  intro t ht
  have h1 : Tendsto (fun s ↦ 2 * G 0 * (G 0 - G |s - t|)) (𝓝[Set.Ici 0] t) (𝓝 0) := by
    have h2 : Tendsto (fun s ↦ |s - t|) (𝓝[Set.Ici 0] t) (𝓝[Set.Ici 0] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s ↦ abs_nonneg _⟩
      have : Continuous fun s ↦ |s - t| := by fun_prop
      simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
    have h3 := ((h0.tendsto.comp h2).const_sub (G 0)).const_mul (2 * G 0)
    simpa using h3
  have h4 : Tendsto (fun s ↦ (G s - G t) ^ 2) (𝓝[Set.Ici 0] t) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun s ↦ sq_nonneg _)
      (eventually_nhdsWithin_of_forall fun s hs ↦ key s t hs ht) h1
  have h5 : Tendsto (fun s ↦ |G s - G t|) (𝓝[Set.Ici 0] t) (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using h4.sqrt
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa only [Real.dist_eq] using h5)

/-- **A kernel flat at zero has no critical diagonal**: every diagonal from `(p + r) / 2 · G 0` on
leaves a negative entry on some grid. -/
theorem hasNegativeEntry_of_flat
    (hΓ : PosDefKernel G)
    (hG₀ : ∀ s, 0 ≤ s → 0 ≤ G s) (hanti : AntitoneOn G (Set.Ici 0))
    (hne : ∃ s, 0 < s ∧ G s ≠ G 0) (hd : HasDerivWithinAt G 0 (Set.Ici 0) 0)
    (hp : 0 < p) (hr : 0 < r) (hD : (p + r) / 2 * G 0 ≤ D) : HasNegativeEntry G p r D := by
  have ha := hΓ.apply_zero_pos
  have hG := hΓ.continuousOn ha hd.continuousWithinAt
  have key {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p) (hD : (p + r) / 2 * G 0 ≤ D) :
      HasNegativeEntry G p r D := by
    rcases lt_or_ge D (p * G 0) with hlt | hge
    · exact hasNegativeEntry_of_lt hG ha hr.le hrp hD hlt
    have hp := hr.trans_le hrp
    obtain ⟨u, w, hu, hw, huw⟩ := exists_faster_decay (K := p * G 0) hanti hG hne hd
      (mul_nonneg hp.le ha.le) hr
    exact (hasNegativeEntry_three_dates hΓ hG₀ hr.le hrp hp hu hw
      (hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu.le) hu.le)
      (hanti (Set.mem_Ici.2 hw.le) (Set.mem_Ici.2 (by linarith)) (by linarith)) huw).of_le
      hΓ hG hr.le hrp hp hge
  rcases le_total r p with hrp | hpr
  · exact key hr hrp hD
  · exact (key hp hpr (by rwa [add_comm r p])).reverse

/-! ### Equal weights -/

/-- **The least quadratic form at a prescribed sum solves the linear system.** At distinct dates,
for a positive definite kernel and `σ ≥ 0`, let `x` solve `M x = 1` for the matrix `M` with the
entries `G |tᵢ - tⱼ|`, plus `σ` on the diagonal. Then `x` has a positive sum, and for every `V` the
vector `x` scaled to the sum `V` is the only minimizer of `∑ᵢ ∑ⱼ zᵢ zⱼ G |tᵢ - tⱼ| + σ ∑ᵢ zᵢ²`
among the vectors of sum `V`. -/
theorem isMinOn_quadForm_add_sq_iff (hΓ : PosDefKernel G) {t : Fin n → ℝ}
    (ht : Function.Injective t) {σ : ℝ} (hσ : 0 ≤ σ) {x : Fin n → ℝ} (hx0 : x ≠ 0)
    (hx : weightedMatrix G 1 1 (G 0 + σ) t *ᵥ x = 1) :
    0 < ∑ j, x j ∧ ∀ (V : ℝ) (w : Fin n → ℝ), (∑ i, w i = V ∧
      IsMinOn (fun z : Fin n → ℝ ↦ ∑ i, ∑ j, z i * z j * G |t i - t j| + σ * ∑ i, z i ^ 2)
        {z | ∑ i, z i = V} w) ↔ w = V • ((∑ j, x j)⁻¹ • x) := by
  have hD : (1 + 1) / 2 * G 0 ≤ G 0 + σ := by linarith
  have hpos {z : Fin n → ℝ} (hz : z ≠ 0) :=
    sum_mul_weightedMatrix_mulVec_pos_of_quadForm_pos (hΓ n t ht) (by norm_num) hD hz
  have hS : 0 < ∑ j, x j := by simpa [hx] using hpos hx0
  refine ⟨hS, ?_⟩
  let K : ℝ → ℝ := fun s ↦ G s + if s = 0 then σ else 0
  have hK (k j : Fin n) : K |t k - t j| = weightedMatrix G 1 1 (G 0 + σ) t k j := by
    simp only [K, weightedMatrix, Matrix.of_apply, abs_eq_zero, sub_eq_zero, ht.eq_iff,
      ite_self, one_mul]
    rcases eq_or_ne j k with rfl | h
    · simp only [ite_true, sub_self, abs_zero]
    · simp only [ite_eq_right h, ite_eq_right h.symm, add_zero]
  have hform (z : Fin n → ℝ) : ∑ k, ∑ j, z k * z j * K |t k - t j| =
      ∑ k, ∑ j, z k * z j * G |t k - t j| + σ * ∑ k, z k ^ 2 := by
    have h1 := sum_mul_weightedMatrix_mulVec (G := G) (p := 1) (r := 1) (D := G 0 + σ) t z
    have h2 : ∑ k, ∑ j, z k * z j * K |t k - t j| =
        ∑ k, z k * (weightedMatrix G 1 1 (G 0 + σ) t *ᵥ z) k := by
      simp only [mulVec, dotProduct, mul_sum, hK]
      exact sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ by ring
    rw [h2, h1]
    ring
  have hmin := ConvexDecay.isMinOn_quadForm_iff_eq_smul (G := K) (t := t)
    (y := (∑ j, x j)⁻¹ • x) (l := (∑ j, x j)⁻¹) (fun z _ hz ↦ ?_) ?_ fun k ↦ ?_
  · simpa only [hform] using hmin
  · rw [hform]
    have h1 := hpos hz
    rw [sum_mul_weightedMatrix_mulVec] at h1
    linarith
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hS.ne'
  · have h1 := congrFun hx k
    rw [weightedMatrix_mulVec_apply] at h1
    have h2 : ∑ j, K |t k - t j| * ((∑ j, x j)⁻¹ • x) j =
        (∑ j, x j)⁻¹ * ∑ j, weightedMatrix G 1 1 (G 0 + σ) t k j * x j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by rw [hK, Pi.smul_apply, smul_eq_mul]; ring
    have h3 : ∑ j, weightedMatrix G 1 1 (G 0 + σ) t k j * x j = 1 := h1
    exact h2.trans (by rw [h3, mul_one])

/-- **The least quadratic form at a prescribed sum needs a negative weight.** Let the kernel be
positive definite, nonnegative, nonincreasing and not constant, with right derivative `0` at `0`.
For every `σ ≥ 0` there are finitely many dates and one vector `y` of sum one with a negative entry
such that `V • y` is the only minimizer of `∑ᵢ ∑ⱼ zᵢ zⱼ G |tᵢ - tⱼ| + σ ∑ᵢ zᵢ²` among the vectors of
sum `V`. -/
theorem exists_neg_weight_isMinOn_iff (hΓ : PosDefKernel G) (hG₀ : ∀ s, 0 ≤ s → 0 ≤ G s)
    (hanti : AntitoneOn G (Set.Ici 0)) (hne : ∃ s, 0 < s ∧ G s ≠ G 0)
    (hd : HasDerivWithinAt G 0 (Set.Ici 0) 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ (n : ℕ) (t y : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧ (∃ i, y i < 0) ∧ ∑ i, y i = 1 ∧
      ∀ (V : ℝ) (x : Fin n → ℝ), (∑ i, x i = V ∧
        IsMinOn (fun z : Fin n → ℝ ↦ ∑ i, ∑ j, z i * z j * G |t i - t j| + σ * ∑ i, z i ^ 2)
          {z | ∑ i, z i = V} x) ↔ x = V • y := by
  obtain ⟨n, t, ht, h0, x, hx, i, hi⟩ :=
    hasNegativeEntry_of_flat hΓ hG₀ hanti hne hd one_pos one_pos
      (show (1 + 1) / 2 * G 0 ≤ G 0 + σ by linarith)
  obtain ⟨hS, H⟩ := isMinOn_quadForm_add_sq_iff hΓ ht.injective hσ (by rintro rfl; simp at hi) hx
  refine ⟨n, t, (∑ j, x j)⁻¹ • x, ht, h0, ⟨i, mul_neg_of_pos_of_neg (inv_pos.2 hS) hi⟩, ?_, H⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
  exact inv_mul_cancel₀ hS.ne'

/-! ### The Gaussian kernel -/

/-- The Gaussian kernel is positive definite. -/
theorem posDefKernel_gaussian {ρ : ℝ} (hρ : 0 < ρ) :
    PosDefKernel fun s ↦ Real.exp (-ρ * s ^ 2) := by
  intro n t ht x hx
  obtain ⟨y, hyx⟩ : ∃ y : Fin n → ℝ, ∀ i, y i = x i * Real.exp (-ρ * t i ^ 2) := ⟨_, fun _ ↦ rfl⟩
  have hterm (i j : Fin n) : HasSum
      (fun k : ℕ ↦ y i * y j * ((2 * ρ * t i * t j) ^ k / k.factorial))
      (x i * x j * Real.exp (-ρ * |t i - t j| ^ 2)) := by
    have h1 : x i * x j * Real.exp (-ρ * |t i - t j| ^ 2) =
        y i * y j * Real.exp (2 * ρ * t i * t j) := by
      have h2 : Real.exp (-ρ * |t i - t j| ^ 2) = Real.exp (-ρ * t i ^ 2) *
          Real.exp (-ρ * t j ^ 2) * Real.exp (2 * ρ * t i * t j) := by
        rw [← Real.exp_add, ← Real.exp_add, sq_abs]
        congr 1
        ring
      rw [h2, hyx, hyx]
      ring
    have h3 (z : ℝ) : HasSum (fun k : ℕ ↦ z ^ k / k.factorial) (Real.exp z) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp z
    rw [h1]
    exact (h3 (2 * ρ * t i * t j)).mul_left (y i * y j)
  have hsum := hasSum_sum (s := univ) fun i _ ↦ hasSum_sum (s := univ) fun j _ ↦ hterm i j
  have hk (k : ℕ) : ∑ i, ∑ j, y i * y j * ((2 * ρ * t i * t j) ^ k / k.factorial) =
      (2 * ρ) ^ k / k.factorial * (∑ i, y i * t i ^ k) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, mul_pow]
    ring
  simp only [hk] at hsum
  have hnonneg (k : ℕ) : 0 ≤ (2 * ρ) ^ k / k.factorial * (∑ i, y i * t i ^ k) ^ 2 := by positivity
  by_contra hcon
  refine hx ?_
  have hy : y = 0 := by
    refine eq_zero_of_forall_pow_sum_mul_pow_eq_zero ht fun k ↦ ?_
    have h1 := (le_hasSum hsum (k : ℕ) fun m _ ↦ hnonneg m).trans (not_lt.1 hcon)
    have h2 : 0 < (2 * ρ) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) := by positivity
    exact pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (nonpos_of_mul_nonpos_right h1 h2) (sq_nonneg _))
  funext i
  exact (mul_eq_zero.1 ((hyx i).symm.trans (congrFun hy i))).resolve_right (Real.exp_pos _).ne'

theorem antitoneOn_gaussian {ρ : ℝ} (hρ : 0 < ρ) :
    AntitoneOn (fun s ↦ Real.exp (-ρ * s ^ 2)) (Set.Ici 0) := by
  intro a ha b _ hab
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Set.mem_Ici.1 ha) hab 2) hρ.le
  exact Real.exp_le_exp.2 (by linarith)

theorem exists_gaussian_ne {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s : ℝ, 0 < s ∧ Real.exp (-ρ * s ^ 2) ≠ Real.exp (-ρ * 0 ^ 2) :=
  ⟨1, one_pos, by simpa using hρ.ne'⟩

/-- The Gaussian kernel is flat at zero. -/
theorem hasDerivWithinAt_gaussian (ρ : ℝ) :
    HasDerivWithinAt (fun s ↦ Real.exp (-ρ * s ^ 2)) 0 (Set.Ici 0) 0 := by
  have h1 := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-ρ)).exp).hasDerivWithinAt (s := Set.Ici 0)
  simpa using h1

end MathFinLib.FlatDecay

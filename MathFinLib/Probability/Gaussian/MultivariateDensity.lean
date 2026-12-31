/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The density of a multivariate normal law

Mathlib defines `multivariateGaussian μ S` as the image of the standard normal law under
`x ↦ μ + √S x`. For a positive definite `S` this law has the density

  `(2π)^{-d/2} (det S)^{-1/2} exp(-(y - μ)ᵀ S⁻¹ (y - μ) / 2)`

with respect to the Lebesgue measure. The logarithm of the density is a definition here, because
the likelihood of a sequence of observations is a sum of such logarithms.

## Main definitions

* `gaussianLogDensity`: the logarithm of the density.

## Main results

* `stdGaussian_eq_withDensity`: the density of the standard normal law of `EuclideanSpace ℝ ι`.
* `multivariateGaussian_eq_withDensity`: the density of `multivariateGaussian μ S`, for `S`
  positive definite.

## References

* [S. Särkkä, *Bayesian Filtering and Smoothing*][Sarkka2013], (A.1)

## Tags

multivariate normal law, density, log-likelihood, MSC 60E05, MSC 62H10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal RealInnerProductSpace MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The logarithm of the density of the normal law with mean `μ` and covariance `S`,
`-(d log(2π) + log det S + (y - μ)ᵀ S⁻¹ (y - μ)) / 2`. It is the density of a law only for a
positive definite `S` (`multivariateGaussian_eq_withDensity`). -/
noncomputable def gaussianLogDensity (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  -(Fintype.card ι * Real.log (2 * Real.pi) + Real.log S.det
    + (y - μ).ofLp ⬝ᵥ S⁻¹ *ᵥ (y - μ).ofLp) / 2

theorem measurable_gaussianLogDensity {α : Type*} [MeasurableSpace α]
    {m f : α → EuclideanSpace ℝ ι} (hm : Measurable m) (hf : Measurable f) (S : Matrix ι ι ℝ) :
    Measurable fun a ↦ gaussianLogDensity (m a) S (f a) := by
  have h : Measurable fun z : EuclideanSpace ℝ ι ↦ z.ofLp ⬝ᵥ S⁻¹ *ᵥ z.ofLp :=
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ ι ↦ z.ofLp ⬝ᵥ S⁻¹ *ᵥ z.ofLp).measurable
  exact ((h.comp (hf.sub hm)).const_add _).neg.div_const 2

omit [DecidableEq ι] in
/-- The standard normal law of `EuclideanSpace ℝ ι` has the density
`exp(-(d log(2π) + ‖x‖²)/2)`. -/
theorem stdGaussian_eq_withDensity :
    stdGaussian (EuclideanSpace ℝ ι) = volume.withDensity fun x ↦
      ENNReal.ofReal (Real.exp (-(Fintype.card ι * Real.log (2 * Real.pi) + ‖x‖ ^ 2) / 2)) := by
  set c : ℝ := Fintype.card ι * Real.log (2 * Real.pi) with hc
  have hexp (x : EuclideanSpace ℝ ι) : Real.exp (-(c + ‖x‖ ^ 2) / 2)
      = Real.exp (-c / 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hint (t : EuclideanSpace ℝ ι) : ∫ x : EuclideanSpace ℝ ι,
      Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫)
        = Real.exp (c / 2) * Complex.exp (-‖t‖ ^ 2 / 2) := by
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num) Complex.I t,
      finrank_euclideanSpace]
    congr 1
    · rw [show (Real.pi : ℂ) / (1 / 2) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        show (Fintype.card ι : ℂ) / 2 = ((Fintype.card ι / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), Real.rpow_def_of_pos (by positivity)]
      congr 2
      ring
    · rw [Complex.I_sq]
      congr 1
      ring
  have hi : Integrable fun x : EuclideanSpace ℝ ι ↦ Real.exp (-(c + ‖x‖ ^ 2) / 2) := by
    simp_rw [hexp]
    refine Integrable.const_mul ?_ _
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := 1 / 2) (by norm_num) 0
      (0 : EuclideanSpace ℝ ι)).norm
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h
  have : IsFiniteMeasure (volume.withDensity fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (-(c + ‖x‖ ^ 2) / 2))) :=
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h (x : EuclideanSpace ℝ ι) : (ENNReal.ofReal (Real.exp (-(c + ‖x‖ ^ 2) / 2))).toReal
      • Complex.exp (⟪x, t⟫ * Complex.I)
      = Real.exp (-c / 2) * Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫) := by
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), hexp, Complex.real_smul, Complex.ofReal_mul,
      mul_assoc, Complex.exp_add, real_inner_comm, mul_comm Complex.I]
    push_cast
    rfl
  simp_rw [h]
  rw [integral_const_mul, hint, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show -c / 2 + c / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- **The density of the multivariate normal law**: for a positive definite `S`, the law
`multivariateGaussian μ S` has the density `exp (gaussianLogDensity μ S y)` with respect to the
Lebesgue measure. -/
theorem multivariateGaussian_eq_withDensity (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    multivariateGaussian μ S
      = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (gaussianLogDensity μ S y)) := by
  set A : Matrix ι ι ℝ := CFC.sqrt S with hA
  have hAA : A * A = S := CFC.sqrt_mul_sqrt_self S (nonneg_iff_posSemidef.2 hS.posSemidef)
  have hAt : Aᵀ = A := by
    simpa using (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  have hdet : A.det = √S.det := by simpa using hS.posSemidef.det_sqrt
  have hdet0 : 0 < A.det := hdet ▸ Real.sqrt_pos.2 hS.det_pos
  have hu : IsUnit A.det := hdet0.ne'.isUnit
  have hSinv : S⁻¹ = A⁻¹ * A⁻¹ := by rw [← hAA, Matrix.mul_inv_rev]
  let L := toEuclideanCLM (𝕜 := ℝ) A
  let T := toEuclideanCLM (𝕜 := ℝ) A⁻¹
  have hTL (x) : T (L x) = x := by
    simp [T, L, ← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul _ hu]
  have hq (y : EuclideanSpace ℝ ι) : ‖T y‖ ^ 2 = y.ofLp ⬝ᵥ S⁻¹ *ᵥ y.ofLp := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanCLM, ofLp_toEuclideanCLM, hSinv,
      ← mulVec_mulVec, dotProduct_mulVec y.ofLp A⁻¹, ← mulVec_transpose, transpose_nonsing_inv, hAt]
  have hmap : (volume : Measure (EuclideanSpace ℝ ι)).map L
      = ENNReal.ofReal (Real.exp (-Real.log S.det / 2)) • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ ι)) (f := (L : EuclideanSpace ℝ ι →ₗ[ℝ] _))
      (by simpa [L, coe_toEuclideanCLM_eq_toEuclideanLin, LinearMap.det_toLpLin] using hdet0.ne')
    refine h.trans ?_
    congr 2
    rw [show LinearMap.det (L : EuclideanSpace ℝ ι →ₗ[ℝ] _) = A.det by
      simp [L, coe_toEuclideanCLM_eq_toEuclideanLin, LinearMap.det_toLpLin],
      abs_of_pos (inv_pos.2 hdet0), hdet, neg_div, Real.exp_neg, ← Real.log_sqrt hS.det_pos.le,
      Real.exp_log (Real.sqrt_pos.2 hS.det_pos)]
  ext s hs
  have hm : Measurable fun x ↦ μ + L x := by fun_prop
  rw [multivariateGaussian, Measure.map_apply hm hs, stdGaussian_eq_withDensity,
    withDensity_apply _ (hm hs), withDensity_apply _ hs, ← lintegral_indicator (hm hs),
    ← lintegral_indicator hs]
  conv_rhs => rw [← lintegral_add_left_eq_self _ μ]
  have hg : Measurable fun y ↦ ENNReal.ofReal
      (Real.exp (-(Fintype.card ι * Real.log (2 * Real.pi) + ‖T y‖ ^ 2) / 2)) := by fun_prop
  have hG : Measurable fun y ↦ s.indicator (fun y ↦ ENNReal.ofReal
      (Real.exp (-(Fintype.card ι * Real.log (2 * Real.pi) + ‖T (y - μ)‖ ^ 2) / 2))) (μ + y) :=
    ((hg.comp (measurable_id.sub_const μ)).indicator hs).comp (measurable_const_add μ)
  have h1 : ∫⁻ x, ((fun x ↦ μ + L x) ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal
        (Real.exp (-(Fintype.card ι * Real.log (2 * Real.pi) + ‖x‖ ^ 2) / 2))) x
      = ∫⁻ y, s.indicator (fun y ↦ ENNReal.ofReal
        (Real.exp (-(Fintype.card ι * Real.log (2 * Real.pi) + ‖T (y - μ)‖ ^ 2) / 2))) (μ + y)
        ∂(volume.map L) := by
    rw [lintegral_map hG L.continuous.measurable]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : μ + L x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by exact hx), add_sub_cancel_left, hTL]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by exact hx)]
  refine h1.trans ?_
  rw [hmap, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hG]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : μ + y ∈ s
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, gaussianLogDensity, hq]
    congr 2
    ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

end MathFinLib

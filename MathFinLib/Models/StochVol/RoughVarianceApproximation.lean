/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.RoughHeston
public import MathFinLib.Probability.Brownian.SDE.ScalarSolution
public import MathFinLib.Probability.Brownian.SDE.VolterraExistence

/-!
# Lipschitz approximations of rough Heston variance

Below the cutoff `δ` the approximating drift is `κ * θ` and the approximating diffusion
vanishes. In particular the drift is inward there when `κ * θ ≥ 0`. These are coefficient
boundary conditions, not a proof that the approximating paths are nonnegative. The existence
result is for each fixed positive cutoff and does not provide stochastic bounds uniform in `δ`
or a limiting weak solution.

## Main definitions

* `roughVarianceDriftApprox`, `roughVarianceDiffusionApprox`: the shifted drift and square root.

## Main results

* `roughVarianceApprox_boundary`: the values of both coefficients below the cutoff.
* `roughVarianceDriftApprox_error`, `roughVarianceDiffusionApprox_error`: uniform errors against
  the positive-part coefficients.
* `roughVarianceApprox_error_heston`: the same bounds for the actual Heston variance row on
  nonnegative states.
* `lipschitzWith_roughVarianceDriftApprox`, `lipschitzWith_roughVarianceDiffusionApprox`:
  global Lipschitz bounds.
* `exists_roughVarianceApprox`: a solution for the normalized variance kernel on the given
  Brownian filtration, with all nonnegative moments bounded on each finite time interval.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  the Lipschitz existence theorem (Theorem 3.3) and the boundary conditions (Theorem 3.6).

## Tags

rough Heston, square-root variance, Lipschitz approximation, stochastic Volterra equation,
MSC 60H10, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory FilteredIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

/-- Shift the positive part in the variance drift by `δ`. -/
def roughVarianceDriftApprox (κ θ δ v : ℝ) : ℝ := κ * (θ - max (v - δ) 0)

/-- Clip the square root at `δ` and subtract its value at the cutoff. -/
def roughVarianceDiffusionApprox (ξ δ v : ℝ) : ℝ := ξ * (Real.sqrt (max δ v) - Real.sqrt δ)

/-- Below the cutoff the volatility is zero and the drift is constant. -/
theorem roughVarianceApprox_boundary {κ θ ξ δ v : ℝ} (hv : v ≤ δ) :
    roughVarianceDriftApprox κ θ δ v = κ * θ ∧ roughVarianceDiffusionApprox ξ δ v = 0 := by
  simp [roughVarianceDriftApprox, roughVarianceDiffusionApprox,
    max_eq_right (sub_nonpos.mpr hv), max_eq_left hv]

/-- The drift differs from the positive-part Heston drift by at most `|κ| δ`. -/
theorem roughVarianceDriftApprox_error (κ θ v : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |roughVarianceDriftApprox κ θ δ v - κ * (θ - max v 0)| ≤ |κ| * δ := by
  rw [roughVarianceDriftApprox, show κ * (θ - max (v - δ) 0) - κ * (θ - max v 0) =
    κ * (max v 0 - max (v - δ) 0) by ring, abs_mul]
  have h := abs_max_sub_max_le_abs v (v - δ) (0 : ℝ)
  rw [show v - (v - δ) = δ by ring, abs_of_nonneg hδ] at h
  exact mul_le_mul_of_nonneg_left h (abs_nonneg κ)

/-- The diffusion differs from the positive-part square root by at most `|ξ| √δ`. -/
theorem roughVarianceDiffusionApprox_error (ξ v : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |roughVarianceDiffusionApprox ξ δ v - ξ * Real.sqrt (max v 0)| ≤ |ξ| * Real.sqrt δ := by
  by_cases hv : v ≤ δ
  · rw [(roughVarianceApprox_boundary (κ := 0) (θ := 0) (ξ := ξ) hv).2,
      zero_sub, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (max_le hv hδ)) (abs_nonneg ξ)
  · have hv' := le_of_not_ge hv
    rw [roughVarianceDiffusionApprox, max_eq_right hv', max_eq_left (hδ.trans hv'),
      show ξ * (Real.sqrt v - Real.sqrt δ) - ξ * Real.sqrt v = -(ξ * Real.sqrt δ) by ring,
      abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- On a nonnegative variance state, the scalar cutoff approximates the actual Heston variance
drift and its loading on the first Brownian motion. The second loading is zero in Heston. -/
theorem roughVarianceApprox_error_heston (p : Parameters) (z : Fin 2 → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hz : 0 ≤ z 1) :
    |roughVarianceDriftApprox p.kappa p.theta δ (z 1) - hestonDrift p z 1| ≤ |p.kappa| * δ ∧
    |roughVarianceDiffusionApprox p.xi δ (z 1) - hestonDiffusion p z 1 0| ≤
      |p.xi| * Real.sqrt δ := by
  constructor
  · simpa [hestonDrift, max_eq_left hz] using
      roughVarianceDriftApprox_error p.kappa p.theta (z 1) hδ
  · simpa [hestonDiffusion, hestonLoading, max_eq_left hz] using
      roughVarianceDiffusionApprox_error p.xi (z 1) hδ

/-- The drift approximation is globally Lipschitz with constant `|κ|`. -/
theorem lipschitzWith_roughVarianceDriftApprox (κ θ δ : ℝ) :
    LipschitzWith ‖κ‖₊ (roughVarianceDriftApprox κ θ δ) := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  simp only [Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, roughVarianceDriftApprox]
  rw [show κ * (θ - max (v - δ) 0) - κ * (θ - max (w - δ) 0) =
    κ * (max (w - δ) 0 - max (v - δ) 0) by ring, abs_mul, abs_sub_comm v w]
  have h := abs_max_sub_max_le_abs (w - δ) (v - δ) (0 : ℝ)
  rw [show w - δ - (v - δ) = w - v by ring] at h
  exact mul_le_mul_of_nonneg_left h (abs_nonneg κ)

/-- The diffusion approximation is globally Lipschitz with constant `|ξ| / (2 √δ)`. -/
theorem lipschitzWith_roughVarianceDiffusionApprox (ξ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (|ξ| / (2 * Real.sqrt δ))) (roughVarianceDiffusionApprox ξ δ) := by
  have hpos := Real.sqrt_pos.2 hδ
  have hk : 0 ≤ |ξ| / (2 * Real.sqrt δ) := by positivity
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  simp only [Real.dist_eq, Real.coe_toNNReal _ hk, roughVarianceDiffusionApprox]
  rw [show ξ * (Real.sqrt (max δ v) - Real.sqrt δ) -
    ξ * (Real.sqrt (max δ w) - Real.sqrt δ) =
    ξ * (Real.sqrt (max δ v) - Real.sqrt (max δ w)) by ring, abs_mul]
  have hd : 0 < 2 * Real.sqrt δ := by positivity
  have hden : 2 * Real.sqrt δ ≤ Real.sqrt (max δ v) + Real.sqrt (max δ w) := by
    rw [two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (le_max_left δ v))
      (Real.sqrt_le_sqrt (le_max_left δ w))
  have habs : |Real.sqrt (max δ v) - Real.sqrt (max δ w)| ≤ |v - w| / (2 * Real.sqrt δ) := by
    apply (le_div_iff₀ hd).2
    calc
      _ ≤ |Real.sqrt (max δ v) - Real.sqrt (max δ w)| *
          (Real.sqrt (max δ v) + Real.sqrt (max δ w)) :=
        mul_le_mul_of_nonneg_left hden (abs_nonneg _)
      _ = |max δ v - max δ w| := by
        rw [← abs_of_nonneg (hd.le.trans hden), ← abs_mul]
        congr 1
        rw [show (Real.sqrt (max δ v) - Real.sqrt (max δ w)) *
            (Real.sqrt (max δ v) + Real.sqrt (max δ w)) =
            Real.sqrt (max δ v) ^ 2 - Real.sqrt (max δ w) ^ 2 by ring,
          Real.sq_sqrt (hδ.le.trans (le_max_left δ v)),
          Real.sq_sqrt (hδ.le.trans (le_max_left δ w))]
      _ ≤ |v - w| := by
        simpa only [max_comm δ v, max_comm δ w] using abs_max_sub_max_le_abs v w δ
  exact (mul_le_mul_of_nonneg_left habs (abs_nonneg ξ)).trans_eq (by ring)

/-- A cutoff-independent growth bound for the scalar coefficients, valid at every nonnegative
cutoff. This is a deterministic estimate, not a bound on stochastic moments. -/
theorem roughVarianceApprox_growth (κ θ ξ v : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |roughVarianceDriftApprox κ θ δ v| ≤ |κ| * (|θ| + |v|) ∧
    |roughVarianceDiffusionApprox ξ δ v| ≤ |ξ| * (|v| + 1) := by
  have hv : max v 0 ≤ |v| := max_le (le_abs_self v) (abs_nonneg v)
  have hs : Real.sqrt (max v 0) ≤ |v| + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hv.trans ?_⟩
    nlinarith [abs_nonneg v, sq_nonneg |v|]
  constructor
  · rw [roughVarianceDriftApprox, abs_mul, sub_eq_add_neg]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg κ)
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_neg, abs_of_nonneg (le_max_right (v - δ) 0)]
    exact (max_le_max (sub_le_self v hδ) le_rfl).trans hv
  · by_cases hvδ : v ≤ δ
    · rw [(roughVarianceApprox_boundary (κ := κ) (θ := θ) (ξ := ξ) hvδ).2, abs_zero]
      positivity
    · have hvδ' := le_of_not_ge hvδ
      rw [roughVarianceDiffusionApprox, max_eq_right hvδ', abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hvδ'))]
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ (Real.sqrt_nonneg δ)).trans
          ((Real.sqrt_le_sqrt (le_max_left v 0)).trans hs)) (abs_nonneg ξ)

/-- The two scalar approximants, expressed on the one-coordinate state and driven by one
Brownian coordinate, meet the jointly measurable Lipschitz coefficient conditions. -/
theorem isLipschitzCoeff_roughVarianceApprox (κ θ ξ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsLipschitzCoeff
      (fun _ (x : Unit → ℝ) (_ : Unit) ↦ roughVarianceDriftApprox κ θ δ (x ()))
      (fun _ x (_ _ : Unit) ↦ roughVarianceDiffusionApprox ξ δ (x ())) :=
  isLipschitzCoeff_scalar (lipschitzWith_roughVarianceDriftApprox κ θ δ)
    (fun _ ↦ lipschitzWith_roughVarianceDiffusionApprox ξ hδ)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- Each positive cutoff gives an actual solution of the scalar variance equation with the
normalized fractional kernel. The state is read at its sole coordinate `()`. The solution
is continuous and adapted, starts from `v₀` almost surely, and has bounded moments on finite
horizons for this cutoff. Nonnegativity of its paths is not asserted. -/
theorem exists_roughVarianceApprox (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    {H δ : ℝ} (hH : 0 < H) (hH₂ : H ≤ 1 / 2) (hδ : 0 < δ) (κ θ ξ v₀ : ℝ) :
    ∃ X : ℝ≥0 → Ω → Unit → ℝ,
      (∀ T, IsVolterraSolution hB
        (convCoeff (roughVarianceKernel H) (fun _ x _ ↦ roughVarianceDriftApprox κ θ δ (x ())))
        (convCoeff (roughVarianceKernel H) (fun _ x _ _ ↦ roughVarianceDiffusionApprox ξ δ (x ())))
        T (fun _ _ _ ↦ v₀) X) ∧
      (∀ᵐ ω ∂μ, X 0 ω () = v₀) ∧
      ∀ q : ℝ, 0 ≤ q → ∀ T : ℝ≥0, ∃ M : ℝ≥0∞, M ≠ ∞ ∧
        ∀ t ≤ T, ∫⁻ ω, ‖X t ω ()‖ₑ ^ q ∂μ ≤ M := by
  obtain ⟨X, hX, hM⟩ := exists_isVolterraSolution_of_isLipschitzCoeff hB hBc h0
    (isVolterraKernel_roughVarianceKernel hH hH₂) (isLipschitzCoeff_roughVarianceApprox κ θ ξ hδ)
    (g := fun _ _ ↦ v₀) continuous_const
  refine ⟨X, hX, ((hX 0).zero_ae hBc).mono (fun ω h ↦ congrFun h ()), ?_⟩
  simpa only [enorm_unit] using hM

end MathFinLib.Heston

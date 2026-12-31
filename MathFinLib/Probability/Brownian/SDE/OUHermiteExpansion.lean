/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.SDE.OUHermiteBasis
public import MathFinLib.Probability.Brownian.SDE.OUSemigroup

/-!
# The Hermite expansion of the Ornstein–Uhlenbeck semigroup in `L²` of the stationary law

Let `P_t` be the semigroup `ouSemigroup` of `dX = −κX dt + σ dW` with `κ > 0`, and `π = N(0, s²)`
its stationary law, `2κs² = σ²` with `s > 0`. On `L²(π)` and for `t ≥ 0`, `P_t` is symmetric and
diagonal in the Hermite basis `φ_n(x) = He_n(x/s)/√n!` of `OUHermiteBasis.lean`:

`P_t f = ∑ₙ e^{−nκt} c_n(f) φ_n`, with `c_n(f) = ∫ φ_n f dπ`.

Symmetry comes from the stationary pair. For `X ~ π` and an independent noise `W` with the terminal
variance `s²(1 − e^{−2κt})`, the pairs `(X, e^{−κt}X + W)` and `(e^{−κt}X + W, X)` have one law,
which is the reversibility of the process at two times. The coefficients of `P_t f` are then those
of `f` multiplied by the eigenvalues, and the expansion is the basis expansion of `P_t f`.

`ouSemigroup` acts on functions. `ouSemigroup_ae_congr` and `memLp_ouSemigroup` say that it acts
on `L²(π)`.

## Main results

* `ouSemigroup_ae_congr`, `memLp_ouSemigroup`: `P_t` respects `π`-almost everywhere equality and
  maps `L²(π)` into itself.
* `integral_ouSemigroup_mul_comm`: `∫ (P_t f) g dπ = ∫ f (P_t g) dπ`.
* `ouSemigroup_hermiteMode`: `P_t φ_n = e^{−nκt} φ_n` at every point.
* `hermiteCoeff_ouSemigroup`: `c_n(P_t f) = e^{−nκt} c_n(f)`.
* `hasSum_ouSemigroup`: the expansion of `P_t f`, as a sum in `L²(π)`.
* `variance_ouSemigroup_le`: `Var_π(P_t f) ≤ e^{−2κt} Var_π(f)`, with equality at `f(x) = x`
  (`variance_ouSemigroup_id`).
* `hasSum_covariance_ouSemigroup`: `Cov_π(g, P_t f) = ∑_{n ≥ 1} e^{−nκt} c_n(g) c_n(f)`.
* `hasLaw_stationary_step`, `hasSum_covariance_stationary`: the variable `e^{−κt}X + W` has the
  law `π` again, and the covariance of `g(X)` and `f(e^{−κt}X + W)` is the same sum.

## Scope

The statements are about the transition operators `P_t`. The generator as an unbounded self-adjoint
operator on `L²(π)`, its domain and its spectrum are not treated. Neither is the symmetry for a
general one-dimensional diffusion, which needs boundary conditions.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 14, §14.5 (eq. (14.17),
  the expansion; definition 14.12, reversibility; example 14.3, the Hermite case)
* [G. A. Pavliotis, *Stochastic Processes and Applications*][Pavliotis2014], §4.4

## Tags

Ornstein–Uhlenbeck process, Markov semigroup, Hermite polynomials, spectral decomposition,
reversibility, spectral gap, autocovariance, mean reversion, MSC 60J60, MSC 60G15
-/

@[expose] public section

namespace MathFinLib.OUSemigroup

open MeasureTheory ProbabilityTheory Polynomial OUSpectral
open scoped NNReal ENNReal Nat InnerProductSpace

/-! ### The Gaussian step `(x, w) ↦ a x + w` -/

section Step

variable {s v : ℝ≥0} {a : ℝ} {f g : ℝ → ℝ}

/-- The characteristic function of a pair of independent centred normals. -/
private theorem integral_cexp_prod_gaussianReal (s v : ℝ≥0) (c d : ℝ) :
    ∫ p : ℝ × ℝ, Complex.exp ((c * p.1 + d * p.2 : ℝ) * Complex.I)
        ∂(gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)
      = Complex.exp (-(s ^ 2 * c ^ 2 + v * d ^ 2) / 2) := by
  have h (u : ℝ≥0) (c : ℝ) : ∫ x : ℝ, Complex.exp ((c * x : ℝ) * Complex.I) ∂gaussianReal 0 u
      = Complex.exp (-(u * c ^ 2) / 2) := by
    have := charFun_gaussianReal (μ := 0) (v := u) c
    rw [charFun_apply_real] at this
    simp only [Complex.ofReal_mul, this]
    congr 1
    simp
    ring
  simp only [Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ ↦ Complex.exp ((c * x : ℝ) * Complex.I))
    (fun x : ℝ ↦ Complex.exp ((d * x : ℝ) * Complex.I)), h, h, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The stationary pair is exchangeable**: for `X ~ N(0, s²)` and an independent
`W ~ N(0, s²(1 − a²))`, the pairs `(X, aX + W)` and `(aX + W, X)` have one law. -/
private theorem map_step_swap (hv : (v : ℝ) = s ^ 2 * (1 - a ^ 2)) :
    ((gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)).map (fun p ↦ (p.1, a * p.1 + p.2))
      = ((gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)).map
          (fun p ↦ (a * p.1 + p.2, p.1)) := by
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hL (x y : ℝ) : L (x, y) = L (1, 0) * x + L (0, 1) * y := by
    have : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hvC : (v : ℂ) = s ^ 2 * (1 - a ^ 2) := by exact_mod_cast congrArg Complex.ofReal hv
  rw [charFunDual_apply, charFunDual_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  have h1 (p : ℝ × ℝ) : L (p.1, a * p.1 + p.2)
      = (L (1, 0) + L (0, 1) * a) * p.1 + L (0, 1) * p.2 := by rw [hL]; ring
  have h2 (p : ℝ × ℝ) : L (a * p.1 + p.2, p.1)
      = (L (1, 0) * a + L (0, 1)) * p.1 + L (1, 0) * p.2 := by rw [hL]; ring
  simp_rw [h1, h2]
  rw [integral_cexp_prod_gaussianReal, integral_cexp_prod_gaussianReal, hvC]
  congr 1
  push_cast
  ring

/-- The step preserves the stationary law. -/
private theorem measurePreserving_step (hv : (v : ℝ) = s ^ 2 * (1 - a ^ 2)) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ a * p.1 + p.2)
      ((gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)) (gaussianReal 0 (s ^ 2)) := by
  refine ⟨by fun_prop, ?_⟩
  have h := congrArg (Measure.map Prod.fst) (map_step_swap hv)
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h.symm.trans measurePreserving_fst.map_eq

/-- Averaging over the noise is a contraction of `L²`, so it stays in `L²`. -/
private theorem memLp_integral_step (hv : (v : ℝ) = s ^ 2 * (1 - a ^ 2))
    (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) :
    MemLp (fun x ↦ ∫ w, f (a * x + w) ∂gaussianReal 0 v) 2 (gaussianReal 0 (s ^ 2)) := by
  have hF := hf.comp_measurePreserving (measurePreserving_step hv)
  have hm := hF.aestronglyMeasurable.integral_prod_right'
  refine (memLp_two_iff_integrable_sq hm).2
    (hF.integrable_sq.integral_prod_left.mono' (hm.pow 2) ?_)
  filter_upwards [hF.integrable_sq.prod_right_ae, hF.aestronglyMeasurable.prodMk_left]
    with x hx hx'
  have hL := (memLp_two_iff_integrable_sq hx').2 hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.1 ((variance_eq_sub hL).symm ▸ variance_nonneg _ _)

/-- Fubini for the step. -/
private theorem integral_mul_integral_step (hv : (v : ℝ) = s ^ 2 * (1 - a ^ 2))
    (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) (hg : MemLp g 2 (gaussianReal 0 (s ^ 2))) :
    ∫ x, g x * ∫ w, f (a * x + w) ∂gaussianReal 0 v ∂gaussianReal 0 (s ^ 2)
      = ∫ p, g p.1 * f (a * p.1 + p.2)
          ∂(gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v) := by
  refine ((integral_prod _ ((hg.comp_measurePreserving measurePreserving_fst).integrable_mul
    (hf.comp_measurePreserving (measurePreserving_step hv)))).trans ?_).symm
  simp [integral_const_mul]

/-- The averaging operator is symmetric, by exchangeability of the stationary pair. -/
private theorem integral_mul_integral_step_comm (hv : (v : ℝ) = s ^ 2 * (1 - a ^ 2))
    (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) (hg : MemLp g 2 (gaussianReal 0 (s ^ 2))) :
    ∫ x, g x * ∫ w, f (a * x + w) ∂gaussianReal 0 v ∂gaussianReal 0 (s ^ 2)
      = ∫ x, f x * ∫ w, g (a * x + w) ∂gaussianReal 0 v ∂gaussianReal 0 (s ^ 2) := by
  rw [integral_mul_integral_step hv hf hg, integral_mul_integral_step hv hg hf]
  have hstep := measurePreserving_step hv
  have hfst : MeasurePreserving Prod.fst
      ((gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)) (gaussianReal 0 (s ^ 2)) :=
    measurePreserving_fst
  have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g q.1 * f q.2)
      (((gaussianReal 0 (s ^ 2)).prod (gaussianReal 0 v)).map
        (fun p ↦ (p.1, a * p.1 + p.2))) := by
    refine AEStronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving ⟨by fun_prop, ?_⟩)
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving ⟨by fun_prop, ?_⟩)
    · rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact hfst.map_eq.absolutelyContinuous
    · rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact hstep.map_eq.absolutelyContinuous
  have hmeas' := hmeas
  rw [map_step_swap hv] at hmeas'
  have h := congrArg (fun J ↦ ∫ q : ℝ × ℝ, g q.1 * f q.2 ∂J) (map_step_swap hv)
  rw [integral_map (by fun_prop) hmeas, integral_map (by fun_prop) hmeas'] at h
  simpa only [mul_comm (f _)] using h

end Step

/-! ### The semigroup on `L²` of the stationary law -/

variable {κ σ t : ℝ} {s : ℝ≥0} {f g : ℝ → ℝ}

/-- At the stationary scale the terminal variance is `s²(1 − e^{−2κt})`. -/
private theorem coe_ouVar_toNNReal (hκ : 0 < κ) (h : 2 * κ * s ^ 2 = σ ^ 2) (ht : 0 ≤ t) :
    ((ouVar σ κ t).toNNReal : ℝ) = s ^ 2 * (1 - Real.exp (-(κ * t)) ^ 2) := by
  have hv : ouVar σ κ t = s ^ 2 * (1 - Real.exp (-(κ * t)) ^ 2) := by
    rw [ouVar, ouHeatTime, ← h, ← Real.exp_nat_mul]
    field_simp
    push_cast
    ring_nf
  rw [hv, Real.coe_toNNReal]
  have : Real.exp (-(κ * t)) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))
  nlinarith [sq_nonneg (s : ℝ)]

/-- `P_t f(x) = ∫ f(e^{−κt}x + w) dN(0, ouVar)(w)` for every `f`, at every `t ≥ 0`. -/
private theorem ouSemigroup_eq_integral_step (f : ℝ → ℝ) (hσ : σ ≠ 0) (hκ : 0 < κ) (ht : 0 ≤ t)
    (x : ℝ) : ouSemigroup f σ κ t x
      = ∫ w, f (Real.exp (-(κ * t)) * x + w) ∂gaussianReal 0 (ouVar σ κ t).toNNReal := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [ouSemigroup_zero, ouVar, ouHeatTime]
  have hv := ouVar_pos hσ hκ ht
  rw [← (measurableEmbedding_addLeft (Real.exp (-(κ * t)) * x)).integral_map,
    gaussianReal_map_const_add, zero_add, ouSemigroup_eq_integral (ht := ht),
    integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.2 hv).ne']
  simp_rw [FeynmanKacHeatEquation.heatKernel_shift_eq_gaussianPDFReal hv, smul_eq_mul, mul_comm]

private theorem sigma_ne_zero (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2) : σ ≠ 0 := by
  rintro rfl
  have : (0 : ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 hs
  have : 0 < 2 * κ * (s : ℝ) ^ 2 := by positivity
  simp [h] at this

/-- `P_t` respects almost everywhere equality under the stationary law `π = N(0, s²)`: if `f = g`
`π`-almost everywhere then `P_t f = P_t g` `π`-almost everywhere, for `κ > 0`, `s ≠ 0`, `2κs² = σ²`
and `t ≥ 0`. -/
theorem ouSemigroup_ae_congr (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2) (ht : 0 ≤ t)
    (hfg : f =ᵐ[gaussianReal 0 (s ^ 2)] g) :
    ouSemigroup f σ κ t =ᵐ[gaussianReal 0 (s ^ 2)] ouSemigroup g σ κ t := by
  have hp := (measurePreserving_step (coe_ouVar_toNNReal hκ h ht)).quasiMeasurePreserving.ae hfg
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx
  rw [ouSemigroup_eq_integral_step f (sigma_ne_zero hκ hs h) hκ ht,
    ouSemigroup_eq_integral_step g (sigma_ne_zero hκ hs h) hκ ht]
  exact integral_congr_ae hx

/-- `P_t` maps `L²(π)` into itself, for the stationary law `π = N(0, s²)`,
for `κ > 0`, `s ≠ 0`, `2κs² = σ²` and `t ≥ 0`. -/
theorem memLp_ouSemigroup (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2) (ht : 0 ≤ t)
    (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) :
    MemLp (ouSemigroup f σ κ t) 2 (gaussianReal 0 (s ^ 2)) := by
  rw [funext (ouSemigroup_eq_integral_step f (sigma_ne_zero hκ hs h) hκ ht)]
  exact memLp_integral_step (coe_ouVar_toNNReal hκ h ht) hf

/-- **The semigroup is symmetric in `L²` of the stationary law**: `∫ (P_t f) g dπ = ∫ f (P_t g) dπ`
for `f`, `g` in `L²(π)`, `π = N(0, s²)`, for `κ > 0`, `s ≠ 0`, `2κs² = σ²` and `t ≥ 0`. -/
theorem integral_ouSemigroup_mul_comm (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2)
    (ht : 0 ≤ t) (hf : MemLp f 2 (gaussianReal 0 (s ^ 2)))
    (hg : MemLp g 2 (gaussianReal 0 (s ^ 2))) :
    ∫ x, ouSemigroup f σ κ t x * g x ∂gaussianReal 0 (s ^ 2)
      = ∫ x, f x * ouSemigroup g σ κ t x ∂gaussianReal 0 (s ^ 2) := by
  simp_rw [ouSemigroup_eq_integral_step _ (sigma_ne_zero hκ hs h) hκ ht, mul_comm _ (g _)]
  exact integral_mul_integral_step_comm (coe_ouVar_toNNReal hκ h ht) hf hg

/-- **The Hermite modes are eigenfunctions of the semigroup**: `P_t φ_n(x) = e^{−nκt} φ_n(x)` at
every `x`, for `κ > 0`, `s ≠ 0`, `2κs² = σ²` and `t ≥ 0`. -/
theorem ouSemigroup_hermiteMode (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2)
    (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    ouSemigroup (fun y ↦ (hermiteMode s n).eval y) σ κ t x
      = Real.exp (-(n * κ * t)) * (hermiteMode s n).eval x := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [ouSemigroup_eq_integral_step _ (sigma_ne_zero hκ hs h) hκ ht]
  have harg (w : ℝ) : (Real.exp (-(κ * t)) * x + w) / s
      = Real.exp (-(κ * t)) * (x / s) + (s : ℝ)⁻¹ * w := by ring
  have he : Real.exp (-(n * κ * t)) = Real.exp (-(κ * t)) ^ n := by
    rw [← Real.exp_nat_mul]
    ring_nf
  simp only [hermiteMode, eval_smul, smul_eq_mul, scaledHermite_eval, harg, integral_const_mul]
  rw [integral_hermiteReal_affine (x / s) _ _ _
    (by rw [coe_ouVar_toNNReal hκ h ht]; field_simp), he]
  ring

/-- `P_t` multiplies the `n`-th Hermite coefficient by `e^{−nκt}`: `c_n(P_t f) = e^{−nκt} c_n(f)`
for `f` in `L²(N(0, s²))`, for `κ > 0`, `s ≠ 0`, `2κs² = σ²` and `t ≥ 0`. -/
theorem hermiteCoeff_ouSemigroup (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2)
    (ht : 0 ≤ t) (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) (n : ℕ) :
    hermiteCoeff s (ouSemigroup f σ κ t) n = Real.exp (-(n * κ * t)) * hermiteCoeff s f n := by
  rw [hermiteCoeff, ← integral_ouSemigroup_mul_comm hκ hs h ht (memLp_eval_gaussianReal _ _ _) hf]
  simp_rw [ouSemigroup_hermiteMode hκ hs h ht, mul_assoc, integral_const_mul]
  rfl

/-- **The Hermite expansion of the semigroup**: `P_t f = ∑ₙ e^{−nκt} c_n(f) φ_n`, a convergent sum
in `L²(π)`, for `f` in `L²(π)`, `π = N(0, s²)`, for `κ > 0`, `s ≠ 0`, `2κs² = σ²` and `t ≥ 0`. -/
theorem hasSum_ouSemigroup (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2) (ht : 0 ≤ t)
    (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) :
    HasSum (fun n : ℕ ↦ (Real.exp (-(n * κ * t)) * hermiteCoeff s f n) • hermiteBasis hs n)
      ((memLp_ouSemigroup hκ hs h ht hf).toLp (ouSemigroup f σ κ t)) := by
  simpa only [HilbertBasis.repr_apply_apply, coe_hermiteBasis, inner_hermiteLp,
    hermiteCoeff_ouSemigroup hκ hs h ht hf] using
    (hermiteBasis hs).hasSum_repr ((memLp_ouSemigroup hκ hs h ht hf).toLp _)

/-- `Cov_π(g, P_t f) = ∑_{n ≥ 1} e^{−nκt} c_n(g) c_n(f)` for `f`, `g` in `L²(π)`, `π = N(0, s²)`,
for `κ > 0`, `s ≠ 0`, `2κs² = σ²` and `t ≥ 0`. -/
theorem hasSum_covariance_ouSemigroup (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2)
    (ht : 0 ≤ t) (hf : MemLp f 2 (gaussianReal 0 (s ^ 2)))
    (hg : MemLp g 2 (gaussianReal 0 (s ^ 2))) :
    HasSum (fun n : ℕ ↦ Real.exp (-((n + 1) * κ * t))
        * (hermiteCoeff s g (n + 1) * hermiteCoeff s f (n + 1)))
      cov[g, ouSemigroup f σ κ t; gaussianReal 0 (s ^ 2)] := by
  simpa only [hermiteCoeff_ouSemigroup hκ hs h ht hf, Nat.cast_add, Nat.cast_one,
    mul_left_comm] using hasSum_covariance hs hg (memLp_ouSemigroup hκ hs h ht hf)

/-- **The variance decays at twice the mean-reversion rate**: `Var_π(P_t f) ≤ e^{−2κt} Var_π(f)`
for `f` in `L²(π)`, `π = N(0, s²)`, for `κ > 0`, `s ≠ 0`, `2κs² = σ²` and `t ≥ 0`. The mean `n = 0`
does not contribute, and every other mode decays at least as fast as `n = 1`. -/
theorem variance_ouSemigroup_le (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2)
    (ht : 0 ≤ t) (hf : MemLp f 2 (gaussianReal 0 (s ^ 2))) :
    Var[ouSemigroup f σ κ t; gaussianReal 0 (s ^ 2)]
      ≤ Real.exp (-(2 * κ * t)) * Var[f; gaussianReal 0 (s ^ 2)] := by
  have hP := memLp_ouSemigroup hκ hs h ht hf
  rw [← covariance_self hP.aestronglyMeasurable.aemeasurable,
    ← covariance_self hf.aestronglyMeasurable.aemeasurable]
  refine hasSum_le (fun n ↦ ?_) (hasSum_covariance hs hP hP)
    ((hasSum_covariance hs hf hf).mul_left _)
  rw [hermiteCoeff_ouSemigroup hκ hs h ht hf, mul_mul_mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (mul_self_nonneg _)
  have : 0 ≤ n * (κ * t) := by positivity
  push_cast
  linarith

/-- The variance bound is attained at `f(x) = x`: `Var_π(P_t f) = e^{−2κt} Var_π(f)`,
for `κ > 0`, `s ≠ 0`, `2κs² = σ²` and `t ≥ 0`. -/
theorem variance_ouSemigroup_id (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2)
    (ht : 0 ≤ t) :
    Var[ouSemigroup id σ κ t; gaussianReal 0 (s ^ 2)]
      = Real.exp (-(2 * κ * t)) * Var[id; gaussianReal 0 (s ^ 2)] := by
  have hid : ouSemigroup id σ κ t = fun x ↦ Real.exp (-(κ * t)) * x := by
    rcases ht.eq_or_lt with rfl | ht
    · ext x; simp [ouSemigroup_zero]
    · exact funext fun x ↦ ouSemigroup_id_eq (sigma_ne_zero hκ hs h) hκ ht
  rw [hid, variance_const_mul, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-! ### The stationary process at two times -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X W : Ω → ℝ}

/-- **The law `π = N(0, s²)` is stationary**: if `X ~ π` and `W ~ N(0, ouVar σ κ t)` are
independent, then `e^{−κt}X + W ~ π`, for `κ > 0`, `2κs² = σ²` and `t ≥ 0`. -/
theorem hasLaw_stationary_step (hκ : 0 < κ) (h : 2 * κ * s ^ 2 = σ ^ 2) (ht : 0 ≤ t)
    (hX : HasLaw X (gaussianReal 0 (s ^ 2)) μ)
    (hW : HasLaw W (gaussianReal 0 (ouVar σ κ t).toNNReal) μ) (hXW : IndepFun X W μ) :
    HasLaw (fun ω ↦ Real.exp (-(κ * t)) * X ω + W ω) (gaussianReal 0 (s ^ 2)) μ :=
  (measurePreserving_step (coe_ouVar_toNNReal hκ h ht)).hasLaw.comp (hXW.hasLaw_prod hX hW)

/-- **The stationary covariance at two times**: if `X ~ π = N(0, s²)` and `W ~ N(0, ouVar σ κ t)`
are independent, then `Cov(g(X), f(e^{−κt}X + W)) = ∑_{n ≥ 1} e^{−nκt} c_n(g) c_n(f)` for `f`, `g`
in `L²(π)`, for `κ > 0`, `s ≠ 0`, `2κs² = σ²` and `t ≥ 0`. -/
theorem hasSum_covariance_stationary (hκ : 0 < κ) (hs : s ≠ 0) (h : 2 * κ * s ^ 2 = σ ^ 2)
    (ht : 0 ≤ t) (hf : MemLp f 2 (gaussianReal 0 (s ^ 2)))
    (hg : MemLp g 2 (gaussianReal 0 (s ^ 2))) (hX : HasLaw X (gaussianReal 0 (s ^ 2)) μ)
    (hW : HasLaw W (gaussianReal 0 (ouVar σ κ t).toNNReal) μ) (hXW : IndepFun X W μ) :
    HasSum (fun n : ℕ ↦ Real.exp (-((n + 1) * κ * t))
        * (hermiteCoeff s g (n + 1) * hermiteCoeff s f (n + 1)))
      cov[fun ω ↦ g (X ω), fun ω ↦ f (Real.exp (-(κ * t)) * X ω + W ω); μ] := by
  have hv := coe_ouVar_toNNReal hκ h ht
  have hstep := measurePreserving_step hv
  have hfst : MeasurePreserving Prod.fst ((gaussianReal 0 (s ^ 2)).prod
      (gaussianReal 0 (ouVar σ κ t).toNNReal)) (gaussianReal 0 (s ^ 2)) := measurePreserving_fst
  have hG := hg.comp_measurePreserving hfst
  have hF := hf.comp_measurePreserving hstep
  have hP := memLp_ouSemigroup hκ hs h ht hf
  have hσ := sigma_ne_zero hκ hs h
  have hmean : ∫ x, ouSemigroup f σ κ t x ∂gaussianReal 0 (s ^ 2)
      = ∫ x, f x ∂gaussianReal 0 (s ^ 2) := by
    simpa [ouSemigroup_eq_integral_step _ hσ hκ ht] using
      integral_ouSemigroup_mul_comm hκ hs h ht hf (memLp_const (1 : ℝ))
  convert hasSum_covariance_ouSemigroup hκ hs h ht hf hg using 1
  refine ((hXW.hasLaw_prod hX hW).covariance_comp hG.aestronglyMeasurable.aemeasurable
    hF.aestronglyMeasurable.aemeasurable).trans ?_
  rw [covariance_eq_sub hG hF, covariance_eq_sub hg hP, hmean]
  congr 1
  · refine (integral_mul_integral_step hv hf hg).symm.trans ?_
    simp [ouSemigroup_eq_integral_step _ hσ hκ ht]
  · congr 1
    · exact hfst.hasLaw.integral_comp hg.aestronglyMeasurable
    · exact hstep.hasLaw.integral_comp hf.aestronglyMeasurable

end MathFinLib.OUSemigroup

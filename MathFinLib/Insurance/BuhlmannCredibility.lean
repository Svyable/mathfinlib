/-
Copyright (c) 2026 Adam Kiezun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Kiezun, Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Insurance.CredibilityModel
public import MathFinLib.Probability.Laws.FiniteWeights
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Bühlmann credibility for finite mixtures

A risk with latent parameter `Θ` (prior weights `p`) produces `n` observations that are iid given
`Θ` with law `w Θ` on a finite alphabet (the finite mixture `mixtureLaw`). This is the credibility
model `claimsLaw` of `Insurance/CredibilityModel.lean` with the prior `Measure.ofWeights p` and the
kernel `latentKernel w` (`mixtureLaw_eq_claimsLaw`), and the results below are its results. With
finite weights every observation has a second moment, so the integrability hypotheses drop out.

Write the observations as `Xᵢ = m(Θ) + εᵢ`: the hypothetical mean `m(Θ)` is the common factor with
loading `1` and `εᵢ = Xᵢ - m(Θ)` are the idiosyncratic shocks. This is Sharpe's single-index model,
with the hypothetical mean as the "market": the shocks are uncorrelated with it and with one another
(`covariance_latentMean_shock`, `covariance_shock_shock`), and each has variance `s² = E[σ²(Θ)]`
(`variance_shock`). With `a = Var m(Θ)` and `κ = s²/a`, the credibility factor `Z = n/(n + κ)` is
the regression coefficient of `m(Θ)` on the sample mean (`beta_latentMean_sampleMean`), and the
premium `μ + Z (X̄ - μ)` is the best affine predictor of `m(Θ)` (`buhlmann_mse_le`). As `n → ∞` the
idiosyncratic term `s²/n` of `Var X̄` diversifies away and `Z → 1` (`tendsto_credibilityFactor`).

## Main definitions

* `MathFinLib.IsLatentModel`: `p` and each `w θ` are probability weights.
* `MathFinLib.mixtureLaw`: the law on `Θ × (Fin n → Ξ)` with weight `p θ * ∏ i, w θ (x i)`.
* `MathFinLib.iidKernel`: the kernel `θ ↦ Measure.pi fun _ : Fin n ↦ w θ` of `n` iid draws;
  `MathFinLib.mixtureLaw_eq_compProd` shows `mixtureLaw` is the kernel mixture `Π ⊗ₘ iidKernel`.
* `MathFinLib.latentKernel`: the kernel `θ ↦ w θ` of one observation.
* `MathFinLib.condMean`, `MathFinLib.condVar`: the mean and variance of `v` under the weights `w θ`.
* `MathFinLib.collectiveMean`, `MathFinLib.varianceHypotheticalMean`,
  `MathFinLib.expectedProcessVariance`, `MathFinLib.credibilityConstant`: `μ`, `a`, `s²`,
  `κ = s²/a`.

## Main results

* `MathFinLib.mixtureLaw_eq_claimsLaw`: the finite mixture is an instance of `claimsLaw`.
* `MathFinLib.variance_sampleMean`: `Var X̄ = a + s²/n`.
* `MathFinLib.covariance_latentMean_sampleMean`: `Cov(m(Θ), X̄) = a`.
* `MathFinLib.beta_latentMean_sampleMean`: `beta Cov(m, X̄) Var X̄ = n/(n + κ)`.
* `MathFinLib.buhlmann_mse_le`: `μ + n/(n + κ) (X̄ - μ)` is the best affine predictor of `m(Θ)`.
* `MathFinLib.credibilityFactor_mem_Icc` and `MathFinLib.tendsto_credibilityFactor`: `0 ≤ Z ≤ 1` and
  `Z → 1`.

## References

* [H. Bühlmann and A. Gisler, *A Course in Credibility Theory and its
  Applications*][BuhlmannGisler2005], §3.1
* [Sharpe, *A simplified model for portfolio analysis*][Sharpe1963]

## Tags

credibility, Bühlmann model, single-index model, latent mixture, best affine predictor,
MSC 62P05, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace MathFinLib

variable {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ] [MeasurableSpace Θ] [MeasurableSpace Ξ]
  [MeasurableSingletonClass Θ] [MeasurableSingletonClass Ξ]

/-- A latent model: `p` are the prior weights on the risk parameter and `w θ` the weights of an
observation given `θ`. -/
structure IsLatentModel (p : Θ → ℝ) (w : Θ → Ξ → ℝ) : Prop where
  p_nonneg : ∀ θ, 0 ≤ p θ
  p_sum : ∑ θ, p θ = 1
  w_nonneg : ∀ θ ξ, 0 ≤ w θ ξ
  w_sum : ∀ θ, ∑ ξ, w θ ξ = 1

/-- **The finite latent mixture**: the law on `Θ × (Fin n → Ξ)` with weight
`p θ * ∏ i, w θ (x i)`, so the `n` observations are iid with law `w θ` given the parameter `θ`. -/
noncomputable def mixtureLaw (n : ℕ) (p : Θ → ℝ) (w : Θ → Ξ → ℝ) : Measure (Θ × (Fin n → Ξ)) :=
  Measure.ofWeights Finset.univ fun ω ↦ p ω.1 * ∏ i, w ω.1 (ω.2 i)

/-- The mean `∫ v` under the weights `w`: the hypothetical mean `m(θ)` for `w = w θ`. -/
noncomputable def condMean (w : Ξ → ℝ) (v : Ξ → ℝ) : ℝ :=
  ∫ ξ, v ξ ∂Measure.ofWeights Finset.univ w

/-- The variance of `v` under the weights `w`: the process variance `σ²(θ)` for `w = w θ`. -/
noncomputable def condVar (w : Ξ → ℝ) (v : Ξ → ℝ) : ℝ :=
  variance v (Measure.ofWeights Finset.univ w)

/-- The collective mean `μ = E[m(Θ)]`. -/
noncomputable def collectiveMean (p : Θ → ℝ) (w : Θ → Ξ → ℝ) (v : Ξ → ℝ) : ℝ :=
  ∫ θ, condMean (w θ) v ∂Measure.ofWeights Finset.univ p

/-- The variance of the hypothetical means `a = Var m(Θ)`. -/
noncomputable def varianceHypotheticalMean (p : Θ → ℝ) (w : Θ → Ξ → ℝ) (v : Ξ → ℝ) : ℝ :=
  variance (fun θ ↦ condMean (w θ) v) (Measure.ofWeights Finset.univ p)

/-- The expected process variance `s² = E[σ²(Θ)]`. -/
noncomputable def expectedProcessVariance (p : Θ → ℝ) (w : Θ → Ξ → ℝ) (v : Ξ → ℝ) : ℝ :=
  ∫ θ, condVar (w θ) v ∂Measure.ofWeights Finset.univ p

/-- The credibility constant `κ = s²/a`. -/
noncomputable def credibilityConstant (p : Θ → ℝ) (w : Θ → Ξ → ℝ) (v : Ξ → ℝ) : ℝ :=
  expectedProcessVariance p w v / varianceHypotheticalMean p w v

/-- The hypothetical mean `m(Θ)` as a random variable on the mixture. -/
noncomputable def latentMean (n : ℕ) (w : Θ → Ξ → ℝ) (v : Ξ → ℝ) (ω : Θ × (Fin n → Ξ)) : ℝ :=
  condMean (w ω.1) v

/-- The idiosyncratic shock `εᵢ = Xᵢ - m(Θ)`. -/
noncomputable def shock (n : ℕ) (w : Θ → Ξ → ℝ) (v : Ξ → ℝ) (i : Fin n)
    (ω : Θ × (Fin n → Ξ)) : ℝ :=
  v (ω.2 i) - condMean (w ω.1) v

variable {n : ℕ} {p : Θ → ℝ} {w : Θ → Ξ → ℝ} {v : Ξ → ℝ}

omit [MeasurableSingletonClass Θ] [MeasurableSingletonClass Ξ] in
theorem isProbabilityMeasure_mixtureLaw (hm : IsLatentModel p w) :
    IsProbabilityMeasure (mixtureLaw n p w) :=
  Measure.isProbabilityMeasure_ofWeights
    (fun ω _ ↦ mul_nonneg (hm.p_nonneg _) (Finset.prod_nonneg fun i _ ↦ hm.w_nonneg _ _))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum, ← Fintype.prod_sum, hm.w_sum, hm.p_sum])

omit [MeasurableSingletonClass Ξ] in
/-- **The kernel of `n` iid draws**: the parameter `θ` goes to the product law
`Measure.pi fun _ : Fin n ↦ w θ` of `n` observations iid with law `w θ`. -/
noncomputable def iidKernel (n : ℕ) (w : Θ → Ξ → ℝ) : Kernel Θ (Fin n → Ξ) :=
  Kernel.ofFunOfCountable fun θ ↦ Measure.pi fun _ : Fin n ↦ Measure.ofWeights Finset.univ (w θ)

/-- **The finite latent mixture is the kernel mixture**: `mixtureLaw n p w` is the prior
`Measure.ofWeights Finset.univ p` composed with the kernel of `n` iid draws,
`Π ⊗ₘ (θ ↦ Measure.pi fun _ : Fin n ↦ w θ)`, with Mathlib's `Measure.pi` carrying the iid
structure. -/
theorem mixtureLaw_eq_compProd (hm : IsLatentModel p w) :
    mixtureLaw n p w = Measure.ofWeights Finset.univ p ⊗ₘ iidKernel n w := by
  have : IsProbabilityMeasure (Measure.ofWeights Finset.univ p) :=
    Measure.isProbabilityMeasure_ofWeights (fun θ _ ↦ hm.p_nonneg θ) hm.p_sum
  have (θ : Θ) : IsProbabilityMeasure (Measure.ofWeights Finset.univ (w θ)) :=
    Measure.isProbabilityMeasure_ofWeights (fun ξ _ ↦ hm.w_nonneg θ ξ) (hm.w_sum θ)
  have : IsMarkovKernel (iidKernel n w) := ⟨fun θ ↦ by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ Measure.ofWeights Finset.univ (w θ))
    infer_instance⟩
  refine Measure.ext_of_singleton fun ⟨θ, x⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, mixtureLaw, Set.singleton_prod_singleton, Measure.ofWeights_singleton,
    Measure.ofWeights_singleton]
  change _ = (Measure.pi fun _ : Fin n ↦ Measure.ofWeights Finset.univ (w θ)) {x} * _
  rw [Measure.pi_singleton, ENNReal.ofReal_mul (hm.p_nonneg θ),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hm.w_nonneg θ (x i), mul_comm]
  simp only [Measure.ofWeights_singleton]

/-! ### The finite mixture as an instance of the general model -/

omit [Fintype Θ] [MeasurableSingletonClass Ξ] in
/-- The kernel of one observation: the parameter `θ` goes to the law with weights `w θ`. -/
noncomputable def latentKernel [Countable Θ] (w : Θ → Ξ → ℝ) : Kernel Θ Ξ :=
  Kernel.ofFunOfCountable fun θ ↦ Measure.ofWeights Finset.univ (w θ)

omit [MeasurableSpace Ξ] [MeasurableSingletonClass Θ] [MeasurableSingletonClass Ξ] in
lemma IsLatentModel.isProbabilityMeasure_prior (hm : IsLatentModel p w) :
    IsProbabilityMeasure (Measure.ofWeights Finset.univ p) :=
  Measure.isProbabilityMeasure_ofWeights (fun θ _ ↦ hm.p_nonneg θ) hm.p_sum

omit [MeasurableSingletonClass Ξ] in
lemma IsLatentModel.isMarkovKernel (hm : IsLatentModel p w) : IsMarkovKernel (latentKernel w) :=
  ⟨fun θ ↦ Measure.isProbabilityMeasure_ofWeights (fun ξ _ ↦ hm.w_nonneg θ ξ) (hm.w_sum θ)⟩

/-- **The finite latent mixture is the credibility model** `claimsLaw` with the prior weights `p`
and the kernel of the weights `w`. -/
theorem mixtureLaw_eq_claimsLaw (hm : IsLatentModel p w) [IsMarkovKernel (latentKernel w)] :
    mixtureLaw n p w = claimsLaw n (Measure.ofWeights Finset.univ p) (latentKernel w) :=
  mixtureLaw_eq_compProd hm

/-! ### The single-index structure -/

/-- The idiosyncratic shocks are uncorrelated with the factor `m(Θ)`. -/
theorem covariance_latentMean_shock (hm : IsLatentModel p w) (i : Fin n) :
    cov[latentMean n w v, shock n w v i; mixtureLaw n p w] = 0 := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  rw [mixtureLaw_eq_claimsLaw hm]
  exact covariance_hypotheticalMean_shock (measurable_of_finite v) .of_discrete i

/-- Distinct idiosyncratic shocks are uncorrelated: the observations are conditionally
independent given `Θ`. -/
theorem covariance_shock_shock (hm : IsLatentModel p w) {i j : Fin n} (hij : i ≠ j) :
    cov[shock n w v i, shock n w v j; mixtureLaw n p w] = 0 := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  rw [mixtureLaw_eq_claimsLaw hm]
  exact covariance_claimShock_claimShock (measurable_of_finite v) .of_discrete hij

/-- Each idiosyncratic shock has variance `s² = E[σ²(Θ)]`, the expected process variance. -/
theorem variance_shock (hm : IsLatentModel p w) (i : Fin n) :
    Var[shock n w v i; mixtureLaw n p w] = expectedProcessVariance p w v := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  rw [mixtureLaw_eq_claimsLaw hm]
  exact variance_claimShock (measurable_of_finite v) .of_discrete i

theorem variance_latentMean (hm : IsLatentModel p w) :
    Var[latentMean n w v; mixtureLaw n p w] = varianceHypotheticalMean p w v := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  rw [mixtureLaw_eq_claimsLaw hm]
  exact variance_hypotheticalMean_claimsLaw (measurable_of_finite v)

/-- **The sample-mean variance is the single-index portfolio variance**:
`Var X̄ = a + s²/n`, where `a = Var m(Θ)` and `s² = E[σ²(Θ)]`. The sample mean is the equal-weight
portfolio `∑ (1/n) (1 · m(Θ) + εᵢ)` of the single-index model with the hypothetical mean as the
factor. -/
theorem variance_sampleMean (hm : IsLatentModel p w) (hn : 0 < n) :
    Var[sampleMean n v; mixtureLaw n p w]
      = varianceHypotheticalMean p w v + expectedProcessVariance p w v / n := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  rw [mixtureLaw_eq_claimsLaw hm]
  exact variance_sampleMean_claimsLaw (measurable_of_finite v) .of_discrete hn

/-- The covariance of the factor with the sample mean is the factor variance:
`Cov(m(Θ), X̄) = a`. -/
theorem covariance_latentMean_sampleMean (hm : IsLatentModel p w) (hn : 0 < n) :
    cov[latentMean n w v, sampleMean n v; mixtureLaw n p w] = varianceHypotheticalMean p w v := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  rw [mixtureLaw_eq_claimsLaw hm]
  exact covariance_hypotheticalMean_sampleMean (measurable_of_finite v) .of_discrete hn

omit [MeasurableSingletonClass Ξ] in
private lemma credibilityWeight_latentKernel (ha : varianceHypotheticalMean p w v ≠ 0) :
    credibilityWeight n (Measure.ofWeights Finset.univ p) (latentKernel w) v
      = n / (n + credibilityConstant p w v) :=
  credibilityWeight_eq_div (π := Measure.ofWeights Finset.univ p) (κ := latentKernel w) (v := v) ha

/-- **The credibility factor is a regression coefficient**: the CAPM beta of the factor `m(Θ)`
against the sample mean, `Cov(m, X̄)/Var X̄`, is `n/(n + κ)` with `κ = s²/a`. -/
theorem beta_latentMean_sampleMean (hm : IsLatentModel p w) (hn : 0 < n)
    (ha : varianceHypotheticalMean p w v ≠ 0) :
    beta cov[latentMean n w v, sampleMean n v; mixtureLaw n p w]
        Var[sampleMean n v; mixtureLaw n p w] = n / (n + credibilityConstant p w v) := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  rw [mixtureLaw_eq_claimsLaw hm]
  rw [← credibilityWeight_latentKernel ha]
  exact beta_hypotheticalMean_sampleMean (measurable_of_finite v) .of_discrete hn ha

/-- **Bühlmann's credibility premium is the best affine predictor**: among all affine functions
`c + b X̄` of the sample mean, the credibility premium `μ + n/(n + κ) (X̄ - μ)` has the least
mean squared error as a predictor of the hypothetical mean `m(Θ)`. This is
`credibilityPremium_mse_le` for the finite mixture. -/
theorem buhlmann_mse_le (hm : IsLatentModel p w) (hn : 0 < n)
    (ha : varianceHypotheticalMean p w v ≠ 0) (c b : ℝ) :
    ∫ ω, (latentMean n w v ω - (collectiveMean p w v
        + n / (n + credibilityConstant p w v) * (sampleMean n v ω - collectiveMean p w v))) ^ 2
        ∂mixtureLaw n p w
      ≤ ∫ ω, (latentMean n w v ω - (c + b * sampleMean n v ω)) ^ 2 ∂mixtureLaw n p w := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  rw [mixtureLaw_eq_claimsLaw hm]
  rw [← credibilityWeight_latentKernel ha]
  exact credibilityPremium_mse_le (π := Measure.ofWeights Finset.univ p) (κ := latentKernel w)
    (measurable_of_finite v) .of_discrete hn ha c b

omit [MeasurableSingletonClass Θ] [MeasurableSingletonClass Ξ] in
theorem credibilityConstant_nonneg (p : Θ → ℝ) (w : Θ → Ξ → ℝ) (v : Ξ → ℝ) :
    0 ≤ credibilityConstant p w v :=
  div_nonneg (integral_nonneg fun _ ↦ variance_nonneg _ _) (variance_nonneg _ _)

omit [MeasurableSingletonClass Θ] [MeasurableSingletonClass Ξ] in
/-- The credibility factor `n/(n + κ)` lies in `[0, 1]`. -/
theorem credibilityFactor_mem_Icc (p : Θ → ℝ) (w : Θ → Ξ → ℝ) (v : Ξ → ℝ) (n : ℕ) :
    (n : ℝ) / (n + credibilityConstant p w v) ∈ Set.Icc (0 : ℝ) 1 := by
  have hκ := credibilityConstant_nonneg p w v
  exact ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_right hκ) (by positivity)⟩

/-- As the number of observations grows the credibility factor tends to `1`: the idiosyncratic
term `s²/n` of the sample-mean variance diversifies away. -/
theorem tendsto_credibilityFactor (κ : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + κ)) atTop (𝓝 1) :=
  tendsto_natCast_div_add_atTop κ

end MathFinLib

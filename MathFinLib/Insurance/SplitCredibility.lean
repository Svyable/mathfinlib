/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Insurance.LatentMixture
public import MathFinLib.Risk.Credit.TrancheLoss

/-!
# The primary loss of one claim and the excess loss of another

Experience rating splits a claim `X` at a point `K` into the **primary loss** `min X K` and the
**excess loss** `min X C - min X K`, where `C` caps the claim. In the credibility model the claims
of one insured are independent given a risk parameter `Θ`, so two of them are related only through
`Θ`: the covariance of `f(Xᵢ)` and `g(Xⱼ)` is the covariance of their conditional means
`E[f(X) | Θ]` and `E[g(X) | Θ]` (`covariance_apply_apply_mixtureLaw`).

Hong conjectures that the correlation between the primary loss of one claim and the excess loss of
another is nondecreasing in `K` and in `C`. It is neither
(`exists_primaryExcessCorrelation_not_monotone`). In the example a claim is `10` with probability
`1/10` whatever the parameter is, and otherwise `0` in the good class and `2` in the bad one.

* Raising the cap `C` from `2` to `10` adds the rare claim to the excess loss. It says nothing about
  the parameter, so the covariance stays the same, the variance grows, and the correlation falls
  from `9/11` to below `1/5`.
* Raising the split `K` from `1` to `2` moves all that the parameter decides into the primary loss.
  The correlation falls to `0`.

The claims of the example take three values. Claims with a density, the sign of the correlation and
the correlation of aggregate losses are not treated.

## Main definitions

* `primaryLoss`, `excessLoss`: the two parts of a claim. The excess loss is the loss of the tranche
  `[K, C]`, not divided by its width (`excessLoss_eq_mul_tranchePayoff`).
* `primaryExcessCorrelation`: the correlation of the primary loss of claim `i` with the excess loss
  of claim `j`.

## Main results

* `covariance_apply_apply_mixtureLaw`: two claims covary through the conditional means only.
* `exists_primaryExcessCorrelation_not_monotone`: the correlation decreases in `C`, and in `K`.

## References

* [Hong, *On the Properties of the Primary Loss and the Excess Loss in NCCI's Experience Rating
  Plan*][Hong2019], Conjecture 5.1
* [H. Bühlmann and A. Gisler, *A Course in Credibility Theory and its
  Applications*][BuhlmannGisler2005], §3.1

## Tags

experience rating, split credibility, primary loss, excess loss, correlation, latent mixture,
JEL G22, MSC 62P05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathFinLib

variable {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ] [MeasurableSpace Θ] [MeasurableSpace Ξ]
  [MeasurableSingletonClass Θ] [MeasurableSingletonClass Ξ] {n : ℕ} {p : Θ → ℝ} {w : Θ → Ξ → ℝ}

/-! ### Two claims with a common parameter -/

private lemma hypotheticalMean_latentKernel (hm : IsLatentModel p w) (f : Ξ → ℝ) (θ : Θ) :
    hypotheticalMean (latentKernel w) f θ = ∑ ξ, w θ ξ * f ξ :=
  Measure.integral_ofWeights _ (fun ξ _ ↦ hm.w_nonneg θ ξ) f

/-- The mean of a function of one claim: the mean over `Θ` of its conditional mean. -/
lemma integral_apply_mixtureLaw (hm : IsLatentModel p w) (f : Ξ → ℝ) (i : Fin n) :
    ∫ ω, f (ω.2 i) ∂mixtureLaw n p w = ∑ θ, p θ * ∑ ξ, w θ ξ * f ξ := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  simp_rw [← hypotheticalMean_latentKernel hm f]
  rw [mixtureLaw_eq_claimsLaw hm, integral_claim .of_finite,
    Measure.integral_ofWeights _ fun θ _ ↦ hm.p_nonneg θ]

/-- The mean of a product of functions of two claims. -/
lemma integral_apply_mul_apply_mixtureLaw (hm : IsLatentModel p w) (f g : Ξ → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    ∫ ω, f (ω.2 i) * g (ω.2 j) ∂mixtureLaw n p w =
      ∑ θ, p θ * ((∑ ξ, w θ ξ * f ξ) * ∑ ξ, w θ ξ * g ξ) := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  simp_rw [← hypotheticalMean_latentKernel hm]
  rw [mixtureLaw_eq_claimsLaw hm]
  refine (integral_claim_mul_claim (f := fun q ↦ f q.2) (g := fun q ↦ g q.2)
    (measurable_of_finite _) (measurable_of_finite _) .of_discrete .of_discrete hij).trans ?_
  exact Measure.integral_ofWeights _ (fun θ _ ↦ hm.p_nonneg θ) _

/-- **Two claims covary through the parameter only**: the covariance of `f(Xᵢ)` and `g(Xⱼ)` is the
covariance of the conditional means `E[f(X) | Θ]` and `E[g(X) | Θ]`. -/
theorem covariance_apply_apply_mixtureLaw (hm : IsLatentModel p w) (f g : Ξ → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    cov[fun ω ↦ f (ω.2 i), fun ω ↦ g (ω.2 j); mixtureLaw n p w] =
      cov[hypotheticalMean (latentKernel w) f, hypotheticalMean (latentKernel w) g;
        Measure.ofWeights Finset.univ p] := by
  have := hm.isProbabilityMeasure_prior
  have := hm.isMarkovKernel
  rw [mixtureLaw_eq_claimsLaw hm]
  exact covariance_claim_claim (measurable_of_finite f) (measurable_of_finite g) .of_discrete
    .of_discrete hij

lemma covariance_apply_apply_mixtureLaw_eq_sum (hm : IsLatentModel p w) (f g : Ξ → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    cov[fun ω ↦ f (ω.2 i), fun ω ↦ g (ω.2 j); mixtureLaw n p w] =
      ∑ θ, p θ * ((∑ ξ, w θ ξ * f ξ) * ∑ ξ, w θ ξ * g ξ) -
        (∑ θ, p θ * ∑ ξ, w θ ξ * f ξ) * ∑ θ, p θ * ∑ ξ, w θ ξ * g ξ := by
  have := isProbabilityMeasure_mixtureLaw (n := n) hm
  rw [covariance_eq_sub .of_discrete .of_discrete]
  simp only [Pi.mul_apply, integral_apply_mixtureLaw hm,
    integral_apply_mul_apply_mixtureLaw hm f g hij]

lemma variance_apply_mixtureLaw (hm : IsLatentModel p w) (f : Ξ → ℝ) (i : Fin n) :
    Var[fun ω ↦ f (ω.2 i); mixtureLaw n p w] =
      ∑ θ, p θ * ∑ ξ, w θ ξ * f ξ ^ 2 - (∑ θ, p θ * ∑ ξ, w θ ξ * f ξ) ^ 2 := by
  have := isProbabilityMeasure_mixtureLaw (n := n) hm
  rw [variance_eq_sub .of_discrete, integral_apply_mixtureLaw hm f]
  congr 1
  exact integral_apply_mixtureLaw hm (fun ξ ↦ f ξ ^ 2) i

/-! ### Primary and excess losses -/

/-- The **primary loss** of a claim `x`: the part up to the split point `K`. -/
def primaryLoss (K x : ℝ) : ℝ := min x K

/-- The **excess loss** of a claim `x`: the part between the split point `K` and the cap `C`. -/
def excessLoss (K C x : ℝ) : ℝ := min x C - min x K

/-- The excess loss is the loss of the tranche that attaches at `K` and detaches at `C`, times its
width. -/
lemma excessLoss_eq_mul_tranchePayoff {K C : ℝ} (h : K < C) (x : ℝ) :
    excessLoss K C x = (C - K) * tranchePayoff K C x := by
  rw [tranchePayoff, mul_div_cancel₀ _ (sub_pos.2 h).ne', excessLoss, posPart_def, posPart_def]
  grind

/-- The correlation of the primary loss of claim `i` with the excess loss of claim `j`, for claims
`v ξ₁, …, v ξₙ` that are independent given the risk parameter. -/
noncomputable def primaryExcessCorrelation (p : Θ → ℝ) (w : Θ → Ξ → ℝ) (v : Ξ → ℝ) (i j : Fin n)
    (K C : ℝ) : ℝ :=
  cov[fun ω ↦ primaryLoss K (v (ω.2 i)), fun ω ↦ excessLoss K C (v (ω.2 j)); mixtureLaw n p w] /
    (√Var[fun ω ↦ primaryLoss K (v (ω.2 i)); mixtureLaw n p w] *
      √Var[fun ω ↦ excessLoss K C (v (ω.2 j)); mixtureLaw n p w])

/-- **The correlation of the primary loss of one claim with the excess loss of another is not
monotone**, neither in the cap `C` nor in the split point `K`. There are two equally likely classes
of risk and three sizes of a claim, and the values hold for any number of claims. All the variances
are positive. -/
theorem exists_primaryExcessCorrelation_not_monotone :
    ∃ (p : Fin 2 → ℝ) (w : Fin 2 → Fin 3 → ℝ) (v : Fin 3 → ℝ), IsLatentModel p w ∧ (∀ ξ, 0 ≤ v ξ) ∧
      ∀ (n : ℕ) (i j : Fin n), i ≠ j →
        0 < Var[fun ω ↦ primaryLoss 1 (v (ω.2 i)); mixtureLaw n p w] ∧
        0 < Var[fun ω ↦ primaryLoss 2 (v (ω.2 i)); mixtureLaw n p w] ∧
        0 < Var[fun ω ↦ excessLoss 1 2 (v (ω.2 j)); mixtureLaw n p w] ∧
        0 < Var[fun ω ↦ excessLoss 1 10 (v (ω.2 j)); mixtureLaw n p w] ∧
        0 < Var[fun ω ↦ excessLoss 2 10 (v (ω.2 j)); mixtureLaw n p w] ∧
        primaryExcessCorrelation p w v i j 1 2 = 9 / 11 ∧
        primaryExcessCorrelation p w v i j 1 10 ∈ Set.Ioo 0 (1 / 5) ∧
        primaryExcessCorrelation p w v i j 2 10 = 0 := by
  have hm : IsLatentModel (![1 / 2, 1 / 2] : Fin 2 → ℝ)
      ![![9 / 10, 0, 1 / 10], ![0, 9 / 10, 1 / 10]] := by
    constructor <;> simp [Fin.forall_fin_succ, Fin.sum_univ_succ] <;> norm_num
  refine ⟨_, _, ![0, 2, 10], hm, by simp [Fin.forall_fin_succ], fun n i j hij ↦ ?_⟩
  have hP (K : ℝ) := variance_apply_mixtureLaw hm (fun ξ ↦ primaryLoss K (![0, 2, 10] ξ)) i
  have hE (K C : ℝ) := variance_apply_mixtureLaw hm (fun ξ ↦ excessLoss K C (![0, 2, 10] ξ)) j
  have hc (K C : ℝ) := covariance_apply_apply_mixtureLaw_eq_sum hm
    (fun ξ ↦ primaryLoss K (![0, 2, 10] ξ)) (fun ξ ↦ excessLoss K C (![0, 2, 10] ξ)) hij
  simp only [primaryExcessCorrelation]
  set μ := mixtureLaw n (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![![9 / 10, 0, 1 / 10], ![0, 9 / 10, 1 / 10]]
  have hP₁ : Var[fun ω ↦ primaryLoss 1 (![0, 2, 10] (ω.2 i)); μ] = 99 / 400 := by
    rw [hP]
    norm_num [Fin.sum_univ_succ, primaryLoss, min_def]
  have hP₂ : Var[fun ω ↦ primaryLoss 2 (![0, 2, 10] (ω.2 i)); μ] = 99 / 100 := by
    rw [hP]
    norm_num [Fin.sum_univ_succ, primaryLoss, min_def]
  have hE₁ : Var[fun ω ↦ excessLoss 1 2 (![0, 2, 10] (ω.2 j)); μ] = 99 / 400 := by
    rw [hE]
    norm_num [Fin.sum_univ_succ, excessLoss, min_def]
  have hE₂ : Var[fun ω ↦ excessLoss 1 10 (![0, 2, 10] (ω.2 j)); μ] = 2691 / 400 := by
    rw [hE]
    norm_num [Fin.sum_univ_succ, excessLoss, min_def]
  have hE₃ : Var[fun ω ↦ excessLoss 2 10 (![0, 2, 10] (ω.2 j)); μ] = 144 / 25 := by
    rw [hE]
    norm_num [Fin.sum_univ_succ, excessLoss, min_def]
  refine ⟨by rw [hP₁]; norm_num, by rw [hP₂]; norm_num, by rw [hE₁]; norm_num,
    by rw [hE₂]; norm_num, by rw [hE₃]; norm_num, ?_, ?_, ?_⟩
  · rw [hc, hP₁, hE₁, Real.mul_self_sqrt (by norm_num)]
    norm_num [Fin.sum_univ_succ, primaryLoss, excessLoss, min_def]
  · have h : cov[fun ω ↦ primaryLoss 1 (![0, 2, 10] (ω.2 i)),
        fun ω ↦ excessLoss 1 10 (![0, 2, 10] (ω.2 j)); μ] = 81 / 400 := by
      rw [hc]
      norm_num [Fin.sum_univ_succ, primaryLoss, excessLoss, min_def]
    rw [h, hP₁, hE₂, ← Real.sqrt_mul (by norm_num)]
    have h₁ : (81 / 80 : ℝ) < √(99 / 400 * (2691 / 400)) := Real.lt_sqrt_of_sq_lt (by norm_num)
    exact ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  · rw [hc]
    norm_num [Fin.sum_univ_succ, primaryLoss, excessLoss, min_def]

end MathFinLib

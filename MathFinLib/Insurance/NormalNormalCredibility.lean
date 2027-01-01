/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.SingleIndexModel
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Exact credibility in the normal-normal model

The claims of a risk are `Xᵢ = Θ + εᵢ`, where the risk parameter `Θ ~ N(m, a)` and the noises
`εᵢ ~ N(0, s)` are independent. Write `X̄` for the mean of `n` claims. The credibility premium is
`m + Z (X̄ - m)` with `Z = n a / (n a + s)`.

In a general credibility model this premium is the best affine predictor of the hypothetical mean
(`buhlmann_mse_le`, on finite alphabets). Here it is the conditional expectation
`E[Θ | X₁, …, Xₙ]`, and also the conditional expectation of the next claim.

The claims follow the single-index model with factor `Θ` and unit loadings, so
`covariance_singleIndex` gives their covariances. The residual `Θ - a / (n a + s) ∑ᵢ Xᵢ` is then
uncorrelated with every claim. It is jointly Gaussian with the claims, hence independent of them,
and its conditional expectation is its mean.

## Main definitions

None.

## Main results

* `condExp_latent_gaussian`: `E[Θ | X₁, …, Xₙ] = m + Z (X̄ - m)`.
* `condExp_nextClaim_gaussian`: `E[Θ + ε' | X₁, …, Xₙ] = m + Z (X̄ - m)` for a noise
  `ε' ~ N(0, s)` independent of the claims.

## References

* [H. Bühlmann and A. Gisler, *A Course in Credibility Theory and its
  Applications*][BuhlmannGisler2005]

## Tags

credibility, exact credibility, normal-normal model, conditional expectation, conjugate prior,
MSC 62P05, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {Θ : Ω → ℝ} {ε : Fin n → Ω → ℝ} {m : ℝ} {a s : ℝ≥0}

/-- The residual `Θ - a / (n a + s) ∑ⱼ Xⱼ` is uncorrelated with every claim. -/
private lemma covariance_residual_claim (hs : s ≠ 0) (hΘ : HasLaw Θ (gaussianReal m a) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P) (i : Fin n) :
    cov[fun ω ↦ Θ ω - a / (n * a + s) * ∑ j, (Θ ω + ε j ω), fun ω ↦ Θ ω + ε i ω; P] = 0 := by
  have hΘ2 : MemLp Θ 2 P := hΘ.hasGaussianLaw.memLp_two
  have hε2 (j : Fin n) : MemLp (ε j) 2 P := (hε j).hasGaussianLaw.memLp_two
  have hX2 (j : Fin n) : MemLp (fun ω ↦ Θ ω + ε j ω) 2 P := hΘ2.add (hε2 j)
  have hΘε (j : Fin n) : cov[Θ, ε j; P] = 0 :=
    (hind.indepFun (i := none) (j := some j) (by simp)).covariance_eq_zero hΘ2 (hε2 j)
  have hεε (j k : Fin n) (hjk : j ≠ k) : cov[ε j, ε k; P] = 0 :=
    (hind.indepFun (i := some j) (j := some k) (by simpa using hjk)).covariance_eq_zero
      (hε2 j) (hε2 k)
  have hΘV : Var[Θ; P] = a := by rw [hΘ.variance_eq, variance_id_gaussianReal]
  have hεV (j : Fin n) : Var[ε j; P] = s := by rw [(hε j).variance_eq, variance_id_gaussianReal]
  have hΘX : cov[Θ, fun ω ↦ Θ ω + ε i ω; P] = a := by
    change cov[Θ, Θ + ε i; P] = a
    rw [covariance_add_right hΘ2 hΘ2 (hε2 i), covariance_self hΘ2.aemeasurable, hΘV, hΘε, add_zero]
  have hXX (j : Fin n) : cov[fun ω ↦ Θ ω + ε j ω, fun ω ↦ Θ ω + ε i ω; P]
      = a + if j = i then (s : ℝ) else 0 := by
    have h := covariance_singleIndex (fun _ : Fin n ↦ (1 : ℝ)) (√(a : ℝ)) hΘ2 hε2 hΘε hεε
      (by rw [hΘV, Real.sq_sqrt a.coe_nonneg]) j i
    simpa only [singleIndexKernel, one_smul, one_mul, Real.sq_sqrt a.coe_nonneg, hεV] using! h
  have hden : (n * a + s : ℝ) ≠ 0 := by positivity
  rw [covariance_fun_sub_left hΘ2 ((memLp_finsetSum _ fun j _ ↦ hX2 j).const_mul _) (hX2 i),
    covariance_const_mul_left, covariance_fun_sum_left hX2 (hX2 i), hΘX]
  simp only [hXX, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [div_mul_cancel₀ _ hden, sub_self]

/-- The residual `Θ - a / (n a + s) ∑ⱼ Xⱼ` is independent of the claims. -/
private lemma indepFun_residual_claims (hs : s ≠ 0) (hΘ : HasLaw Θ (gaussianReal m a) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P) :
    (fun ω ↦ Θ ω - a / (n * a + s) * ∑ j, (Θ ω + ε j ω)) ⟂ᵢ[P] fun ω i ↦ Θ ω + ε i ω := by
  let pr (o : Option (Fin n)) : (Option (Fin n) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj o
  let L : (Option (Fin n) → ℝ) →L[ℝ] (Unit → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.pi fun _ ↦
      pr none - (a / (n * a + s) : ℝ) • ∑ j, (pr none + pr (some j))).prod
      (ContinuousLinearMap.pi fun i ↦ pr none + pr (some i))
  have hjoint := (hind.hasGaussianLaw fun o ↦ by
    cases o with
    | none => exact hΘ.hasGaussianLaw
    | some i => exact (hε i).hasGaussianLaw).map_fun L
  have hL : (fun ω ↦ L fun o ↦ o.elim Θ ε ω) = fun ω ↦
      (fun _ : Unit ↦ Θ ω - a / (n * a + s) * ∑ j, (Θ ω + ε j ω), fun i ↦ Θ ω + ε i ω) := by
    funext ω
    simp [L, pr]
  rw [hL] at hjoint
  exact (hjoint.indepFun_of_covariance_eval fun _ i ↦
    covariance_residual_claim hs hΘ hε hind i).comp (measurable_pi_apply ()) measurable_id

/-- **Exact credibility.** In the normal-normal model the conditional expectation of the risk
parameter `Θ`, given the claims `Xᵢ = Θ + εᵢ`, is the credibility premium `m + Z (X̄ - m)` with
`Z = n a / (n a + s)`. Without claims, `n = 0`, or with a constant parameter, `a = 0`, the weight is
`0` and the premium is the prior mean `m`. -/
theorem condExp_latent_gaussian (hs : s ≠ 0) (hΘm : Measurable Θ) (hεm : ∀ i, Measurable (ε i))
    (hΘ : HasLaw Θ (gaussianReal m a) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P) :
    P[Θ | MeasurableSpace.comap (fun ω (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] fun ω ↦ m + (n * a / (n * a + s) : ℝ) * ((∑ i, (Θ ω + ε i ω)) / n - m) := by
  set w : ℝ := a / (n * a + s) with hw
  have hXm : Measurable fun ω (i : Fin n) ↦ Θ ω + ε i ω := by fun_prop
  have hRm : Measurable fun ω ↦ Θ ω - w * ∑ j, (Θ ω + ε j ω) := by fun_prop
  have hΘi : Integrable Θ P := hΘ.hasGaussianLaw.integrable
  have hεi (i : Fin n) : Integrable (ε i) P := (hε i).hasGaussianLaw.integrable
  have hXi (i : Fin n) : Integrable (fun ω ↦ Θ ω + ε i ω) P := hΘi.add (hεi i)
  have hSi : Integrable (fun ω ↦ w * ∑ j, (Θ ω + ε j ω)) P :=
    (integrable_finsetSum _ fun j _ ↦ hXi j).const_mul w
  have hΘE : P[Θ] = m := by rw [hΘ.integral_eq, integral_id_gaussianReal]
  have hεE (i : Fin n) : P[ε i] = 0 := by rw [(hε i).integral_eq, integral_id_gaussianReal]
  have hXE (i : Fin n) : ∫ ω, Θ ω + ε i ω ∂P = m := by
    rw [integral_add hΘi (hεi i), hΘE, hεE, add_zero]
  have hRE : P[fun ω ↦ Θ ω - w * ∑ j, (Θ ω + ε j ω)] = m - w * (n * m) := by
    rw [integral_sub hΘi hSi, integral_const_mul, integral_finsetSum _ fun j _ ↦ hXi j, hΘE]
    simp [hXE]
  set 𝓕 : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω (i : Fin n) ↦ Θ ω + ε i ω) inferInstance with h𝓕
  have hR : P[fun ω ↦ Θ ω - w * ∑ j, (Θ ω + ε j ω) | 𝓕] =ᵐ[P] fun _ ↦ m - w * (n * m) := by
    rw [← hRE]
    exact condExp_indep_eq hRm.comap_le hXm.comap_le (comap_measurable _).stronglyMeasurable
      (indepFun_residual_claims hs hΘ hε hind)
  have hS : P[fun ω ↦ w * ∑ j, (Θ ω + ε j ω) | 𝓕] = fun ω ↦ w * ∑ j, (Θ ω + ε j ω) :=
    condExp_of_stronglyMeasurable hXm.comap_le
      (((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul w).comp
        (comap_measurable fun ω (i : Fin n) ↦ Θ ω + ε i ω)).stronglyMeasurable hSi
  filter_upwards [hR, condExp_sub hΘi hSi 𝓕] with ω h1 h2
  have h3 : P[Θ | 𝓕] ω - w * ∑ j, (Θ ω + ε j ω) = m - w * (n * m) := by
    rw [← h1, ← congrFun hS ω]
    exact h2.symm
  rw [eq_add_of_sub_eq h3, hw]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp
    ring

/-- **The credibility premium predicts the next claim.** For a noise `ε' ~ N(0, s)` independent of
the claims `Xᵢ = Θ + εᵢ`, the conditional expectation of the next claim `Θ + ε'` given them is the
credibility premium `m + Z (X̄ - m)`. -/
theorem condExp_nextClaim_gaussian {ε' : Ω → ℝ} (hs : s ≠ 0) (hΘm : Measurable Θ)
    (hεm : ∀ i, Measurable (ε i)) (hεm' : Measurable ε')
    (hΘ : HasLaw Θ (gaussianReal m a) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 s) P)
    (hε' : HasLaw ε' (gaussianReal 0 s) P)
    (hind : iIndepFun (fun o : Option (Fin n) ↦ o.elim Θ ε) P)
    (hind' : ε' ⟂ᵢ[P] fun ω (i : Fin n) ↦ Θ ω + ε i ω) :
    P[fun ω ↦ Θ ω + ε' ω |
        MeasurableSpace.comap (fun ω (i : Fin n) ↦ Θ ω + ε i ω) inferInstance]
      =ᵐ[P] fun ω ↦ m + (n * a / (n * a + s) : ℝ) * ((∑ i, (Θ ω + ε i ω)) / n - m) := by
  have hXm : Measurable fun ω (i : Fin n) ↦ Θ ω + ε i ω := by fun_prop
  have h := condExp_indep_eq hεm'.comap_le hXm.comap_le (comap_measurable ε').stronglyMeasurable
    hind'
  rw [hε'.integral_eq, integral_id_gaussianReal] at h
  refine (condExp_add hΘ.hasGaussianLaw.integrable hε'.hasGaussianLaw.integrable _).trans ?_
  filter_upwards [condExp_latent_gaussian hs hΘm hεm hΘ hε hind, h] with ω h1 h2
  rw [Pi.add_apply, h1, h2, add_zero]

end MathFinLib

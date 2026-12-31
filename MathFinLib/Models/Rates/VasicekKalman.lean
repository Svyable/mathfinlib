/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Rates.GaussianShortRateSDE
public import MathFinLib.Models.Rates.VasicekMarketPDE
public import MathFinLib.Probability.Brownian.Reflected.ReflectedOUGaussian
public import MathFinLib.Probability.Filtering.KalmanFilter

/-!
# Vasicek yields quoted with errors as a linear Gaussian state-space model

A short-rate model is estimated from yields. The short rate `r` itself is not observed. At the times
`Δ, 2Δ, …` the yields of a few maturities `τ i` are, each with an error. In the Vasicek model
`dr = κ(θ - r) dt + σ dB` this is a linear Gaussian state-space model:

* the rate at equal steps is an autoregression,
  `r_{(k+1)Δ} = θ(1 - e^{-κΔ}) + e^{-κΔ} r_{kΔ} + w_k`, with independent
  `w_k ~ N(0, σ²(1 - e^{-2κΔ})/(2κ))`;
* the yield of maturity `τ` is affine in the rate, `-log A(τ)/τ + r (1 - e^{-κτ})/(κτ)`.

So the results of `MathFinLib.StateSpaceModel` apply. The Kalman filter gives the law of the short
rate given the quotes, and the likelihood of the parameters is the product of the normal one-step
densities.

The yields are those of the market prices of a unit payment (`vasicekBondPrice`). The mean level
`θ'` of the rate under the pricing measure may differ from its mean level `θ` under the measure of
the quotes. The parameters `κ` and `σ` are the same under both. The starting rate `r₀` is constant.

## Main definitions

* `vasicekYieldModel`: the parameters of the state-space model.
* `vasicekStepNoise`: the noise of one step, a Wiener integral over the step.

## Main results

* `neg_log_vasicekBondPrice_div`: the yield is affine in the short rate.
* `gaussRatePath_succ_mul`: the rate at equal steps is an autoregression on every path.
* `hasLaw_vasicekStepNoise`: the law of the noise of a step.
* `isSolution_vasicekYieldModel`: the rate and the quotes follow the state-space model.

## References

* [O. Vasicek, *An equilibrium characterization of the term structure*][Vasicek1977]
* [S. Särkkä, *Bayesian Filtering and Smoothing*][Sarkka2013], Theorem 4.2

## Tags

Vasicek model, yield curve, Kalman filter, state-space model, estimation, MSC 91G30, MSC 62M10,
JEL E43
-/

@[expose] public section

namespace MathFinLib.Rates

open MeasureTheory ProbabilityTheory Matrix WithLp
open MathFinLib.WienerByParts
open scoped NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Vasicek yield is affine in the short rate**, for `κ > 0`. The yield `-log P(τ, r) / τ` of
the market price `P(τ, r)` of one unit paid after `τ ≥ 0`, when the short rate is `r`, is
`-log A(τ) / τ` plus `r` times the loading `(1 - e^{-κτ})/(κτ)`. -/
theorem neg_log_vasicekBondPrice_div {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W ν)
    (hWm : ∀ s, Measurable (W s)) (θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ) :
    -Real.log (vasicekBondPrice hW hWm θ σ hκ τ r) / τ = -Real.log (vasicekBondA θ σ κ τ) / τ
      + (1 - Real.exp (-(κ * τ))) / (κ * τ) * r := by
  rw [vasicekBondPrice_eq_formula hW hWm θ σ hκ hτ, vasicekBondFormula,
    Real.log_mul (by rw [vasicekBondA]; positivity) (Real.exp_ne_zero _), Real.log_exp,
    vasicekBondB, ← div_div]
  ring

/-- The state-space model of Vasicek yields. The state is the short rate at the times `kΔ`, from
`r₀`, with mean level `θ`. The observations are the zero yields of the maturities `τ i` with an
error of covariance `R`. The bond prices behind them have the mean level `θ'`, that of the pricing
measure. -/
noncomputable def vasicekYieldModel (κ θ θ' σ r₀ Δ : ℝ) (τ : ι → ℝ) (R : Matrix ι ι ℝ) :
    StateSpaceModel Unit ι where
  c := toLp 2 fun _ ↦ θ * (1 - Real.exp (-(κ * Δ)))
  Φ := of fun _ _ ↦ Real.exp (-(κ * Δ))
  Q := of fun _ _ ↦ vasicekSDEVariance σ κ Δ
  a := toLp 2 fun i ↦ -Real.log (vasicekBondA θ' σ κ (τ i)) / τ i
  B := of fun i _ ↦ (1 - Real.exp (-(κ * τ i))) / (κ * τ i)
  R := R
  m₀ := toLp 2 fun _ ↦ r₀
  P₀ := 0

private lemma posSemidef_of_unit {q : ℝ} (hq : 0 ≤ q) :
    (of fun _ _ ↦ q : Matrix Unit Unit ℝ).PosSemidef := by
  have h : (of fun _ _ ↦ q : Matrix Unit Unit ℝ) = q • 1 := by
    ext
    simp
  rw [h]
  exact PosSemidef.one.smul hq

omit [Fintype ι] [DecidableEq ι] in
theorem isAdmissible_vasicekYieldModel (κ θ θ' σ r₀ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (τ : ι → ℝ)
    {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    (vasicekYieldModel κ θ θ' σ r₀ Δ τ R).IsAdmissible where
  posSemidef_P₀ := .zero
  posSemidef_Q := posSemidef_of_unit (vasicekSDEVariance_nonneg σ κ hΔ)
  posDef_R := hR

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma hasLaw_toLp_unit {X : Ω → ℝ} {m : ℝ} {q : ℝ≥0} (h : HasLaw X (gaussianReal m q) μ) :
    HasLaw (fun ω ↦ (toLp 2 fun _ ↦ X ω : EuclideanSpace ℝ Unit))
      (multivariateGaussian (toLp 2 fun _ ↦ m) (of fun _ _ ↦ (q : ℝ))) μ := by
  have hX := h.aemeasurable
  have hg : Measurable fun z : ℝ ↦ (toLp 2 fun _ ↦ z : EuclideanSpace ℝ Unit) := by fun_prop
  refine ⟨by fun_prop, ?_⟩
  have h1 : μ.map (fun ω ↦ (toLp 2 fun _ ↦ X ω : EuclideanSpace ℝ Unit))
      = (gaussianReal m q).map fun z ↦ (toLp 2 fun _ ↦ z : EuclideanSpace ℝ Unit) := by
    rw [← h.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX]
    rfl
  rw [h1]
  refine Measure.ext_of_charFun (funext fun (t : EuclideanSpace ℝ Unit) ↦ ?_)
  rw [charFun_apply, integral_map hg.aemeasurable (by fun_prop),
    charFun_multivariateGaussian (posSemidef_of_unit q.coe_nonneg)]
  have h2 := charFun_gaussianReal (μ := m) (v := q) (t ())
  rw [charFun_apply] at h2
  simp only [RCLike.inner_apply, conj_trivial, PiLp.inner_apply, Finset.univ_unique,
    Finset.sum_singleton, dotProduct, mulVec, of_apply, PUnit.default_eq_unit] at h2 ⊢
  rw [h2]
  congr 1
  push_cast
  ring

/-- The noise that enters the short rate between `kΔ` and `(k+1)Δ`:
`e^{-κ(k+1)Δ} ∫_{kΔ}^{(k+1)Δ} σ e^{κs} dB_s`. -/
noncomputable def vasicekStepNoise (κ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (Δ : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-(κ * ((k + 1 : ℕ) * Δ : ℝ≥0))) * (expWienerIntegral κ σ B ((k + 1 : ℕ) * Δ) ω
    - expWienerIntegral κ σ B (k * Δ) ω)

/-- **The Vasicek rate at equal steps is an autoregression**, for `κ ≠ 0` and on every path:
`r_{(k+1)Δ} = θ(1 - e^{-κΔ}) + e^{-κΔ} r_{kΔ}` plus the noise of the step. -/
theorem gaussRatePath_succ_mul (θ σ r₀ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (B : ℝ≥0 → Ω → ℝ) (Δ : ℝ≥0)
    (k : ℕ) (ω : Ω) :
    gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B ((k + 1 : ℕ) * Δ) ω
      = θ * (1 - Real.exp (-(κ * Δ)))
        + Real.exp (-(κ * Δ)) * gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B (k * Δ) ω
        + vasicekStepNoise κ σ B Δ k ω := by
  have he : Real.exp (-(κ * ((k + 1 : ℕ) * Δ : ℝ≥0)))
      = Real.exp (-(κ * Δ)) * Real.exp (-(κ * (k * Δ : ℝ≥0))) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [gaussRatePath, gaussRatePath, HullWhite.deterministic_const _ _ _ _ hκ,
    HullWhite.deterministic_const _ _ _ _ hκ, mul_div_cancel_left₀ _ hκ, vasicekStepNoise,
    vasicekSDEMean, vasicekSDEMean, he]
  ring

section Noise

variable [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
  (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω)
include hB hBm hBc

/-- The noise of a step is independent of the Wiener integral at the earlier grid times. -/
private lemma indepFun_vasicekStepNoise {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) (Δ : ℝ≥0) (k : ℕ) :
    IndepFun (fun ω (j : Fin (k + 1)) ↦ expWienerIntegral κ σ B (j * Δ) ω)
      (vasicekStepNoise κ σ B Δ k) μ := by
  have hG := isGaussianProcess_expWienerIntegral hB hBm hBc κ σ
  have hL (t) := (hG.hasGaussianLaw_eval t).memLp_two
  have hm (t) : Measurable (expWienerIntegral κ σ B t) :=
    measurable_expWienerIntegral (fun s _ ↦ hBm s) hBc κ σ
  have hN : Measurable (vasicekStepNoise κ σ B Δ k) :=
    ((hm _).sub (hm _)).const_mul _
  have hS : IsGaussianProcess (Sum.elim (fun (j : Fin (k + 1)) ↦ expWienerIntegral κ σ B (j * Δ))
      fun _ : Unit ↦ vasicekStepNoise κ σ B Δ k) μ := by
    classical
    refine hG.of_isGaussianProcess fun s ↦ ?_
    cases s with
    | inl j => exact ⟨{(j * Δ : ℝ≥0)}, .proj ⟨_, by simp⟩, fun ω ↦ rfl⟩
    | inr _ => exact ⟨{(k + 1 : ℕ) * Δ, k * Δ},
        Real.exp (-(κ * ((k + 1 : ℕ) * Δ : ℝ≥0))) • (.proj ⟨(k + 1 : ℕ) * Δ, by simp⟩
          - .proj ⟨k * Δ, by simp⟩), fun ω ↦ rfl⟩
  have h := hS.indepFun_of_covariance_eq_zero (fun j ↦ (hm _).aemeasurable)
    (fun _ ↦ hN.aemeasurable) fun j _ ↦ ?_
  · exact h.comp measurable_id (measurable_pi_apply ())
  have hj : (j : ℝ≥0) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have h1 : (j * Δ : ℝ≥0) ≤ (k + 1 : ℕ) * Δ := by
    gcongr
    exact_mod_cast j.2.le
  have h2 : (j * Δ : ℝ≥0) ≤ k * Δ := by gcongr
  unfold vasicekStepNoise
  rw [covariance_const_mul_right, covariance_fun_sub_right (hL _) (hL _) (hL _),
    ReflectedOU.covariance_expWienerIntegral hB hBm hBc hκ,
    ReflectedOU.covariance_expWienerIntegral hB hBm hBc hκ, min_eq_left (by exact_mod_cast h1),
    min_eq_left (by exact_mod_cast h2), sub_self, mul_zero]

/-- For `κ > 0` the noise of a step is normal, centred, with the variance of the short rate after a
time `Δ`: by `gaussRatePath_succ_mul` it is what the law of the rate at `(k+1)Δ` has beyond that at
`kΔ`. -/
theorem hasLaw_vasicekStepNoise {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) (Δ : ℝ≥0) (k : ℕ) :
    HasLaw (vasicekStepNoise κ σ B Δ k) (gaussianReal 0 (vasicekSDEVariance σ κ Δ).toNNReal) μ := by
  have hG := isGaussianProcess_expWienerIntegral hB hBm hBc κ σ
  have hL (t) := (hG.hasGaussianLaw_eval t).memLp_two
  have hN : HasGaussianLaw (vasicekStepNoise κ σ B Δ k) μ :=
    (hG.hasGaussianLaw_fun_sub (s := (k + 1 : ℕ) * Δ) (t := k * Δ)).map (.lsmul ℝ ℝ _)
  refine ⟨hN.aemeasurable, ?_⟩
  rw [hN.map_eq_gaussianReal]
  congr 2
  · simp only [vasicekStepNoise]
    rw [integral_const_mul, integral_sub ((hL _).integrable one_le_two)
      ((hL _).integrable one_le_two), integral_expWienerIntegral hB hBm hBc,
      integral_expWienerIntegral hB hBm hBc, sub_zero, mul_zero]
  · let r (j : ℕ) := gaussRatePath (fun _ ↦ κ * 0) κ σ 0 B (j * Δ)
    have hr (j : ℕ) := hasLaw_gaussRatePath hB hBm hBc (fun _ ↦ κ * 0) κ σ 0 hκ.ne' (j * Δ)
    have hV (j : ℕ) : Var[r j; μ] = vasicekSDEVariance σ κ (j * Δ : ℝ≥0) := by
      rw [(hr j).variance_eq, variance_id_gaussianReal,
        Real.coe_toNNReal _ (vasicekSDEVariance_nonneg σ κ (NNReal.coe_nonneg _))]
    have hrL : MemLp (r k) 2 μ := (hr k).hasGaussianLaw.memLp_two
    have hi : IndepFun (fun ω ↦ Real.exp (-(κ * Δ)) * r k ω) (vasicekStepNoise κ σ B Δ k) μ :=
      (indepFun_vasicekStepNoise hB hBm hBc hκ σ Δ k).comp
        (φ := fun h : Fin (k + 1) → ℝ ↦ Real.exp (-(κ * Δ))
          * (HullWhite.deterministic (fun _ ↦ κ * 0) κ 0 (k * Δ : ℝ≥0)
            + Real.exp (-(κ * (k * Δ : ℝ≥0))) * h (Fin.last k))) (by fun_prop) measurable_id
    have h := hi.variance_fun_add (hrL.const_mul _) hN.memLp_two
    have he : (fun ω ↦ Real.exp (-(κ * Δ)) * r k ω + vasicekStepNoise κ σ B Δ k ω) = r (k + 1) := by
      funext ω
      simp only [r, gaussRatePath_succ_mul 0 σ 0 hκ.ne' B Δ k ω]
      ring
    rw [he, variance_const_mul, hV, hV] at h
    have h1 : Real.exp (-(2 * κ * ((k + 1 : ℕ) * Δ : ℝ≥0)))
        = Real.exp (-(κ * Δ)) ^ 2 * Real.exp (-(2 * κ * (k * Δ : ℝ≥0))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Real.exp (-(2 * κ * Δ)) = Real.exp (-(κ * Δ)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [vasicekSDEVariance] at h ⊢
    rw [h1] at h
    rw [h2]
    linear_combination -h

end Noise

/-- If `X` is independent of `(Y, Z)` and `Y` of `Z`, then `(X, Y)` is independent of `Z`. -/
private lemma indepFun_prodMk_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ)
    (h : IndepFun X (fun ω ↦ (Y ω, Z ω)) μ) (h' : IndepFun Y Z μ) :
    IndepFun (fun ω ↦ (X ω, Y ω)) Z μ := by
  have hXY : IndepFun X Y μ := h.comp measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) hZ,
    hXY.map_prod_eq_prod_map_map hX hY,
    show (fun ω ↦ ((X ω, Y ω), Z ω)) = MeasurableEquiv.prodAssoc.symm ∘ fun ω ↦ (X ω, (Y ω, Z ω))
      from rfl, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop),
    h.map_prod_eq_prod_map_map hX (by fun_prop), h'.map_prod_eq_prod_map_map hY hZ,
    ← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop),
    MeasurableEquiv.symm_comp_self, Measure.map_id]

/-- **Vasicek yields quoted with errors are a linear Gaussian state-space model.** Let `r` solve
`dr = κ(θ - r) dt + σ dB` from the constant `r₀`, with `κ > 0` and `B` a Brownian motion with
continuous paths. Let `y k i` be the yield of maturity `τ i > 0` at the time `(k+1)Δ` plus the error
`v k i`. The yields are those of the market prices `vasicekBondPrice`, whose mean level `θ'` under
the pricing measure `ν` may differ from `θ`. The errors `v 0, v 1, …` are `N(0, R)`, independent of
each other and of the path of `B`. Then the rate at the times `kΔ` and the quotes `y` follow
`vasicekYieldModel`. -/
theorem isSolution_vasicekYieldModel [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W ν)
    (hWm : ∀ s, Measurable (W s)) {κ : ℝ} (hκ : 0 < κ) (θ θ' σ r₀ : ℝ) (Δ : ℝ≥0)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (R : Matrix ι ι ℝ) {v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hvm : ∀ k, Measurable (v k)) (hv : ∀ k, HasLaw (v k) (multivariateGaussian 0 R) μ)
    (hvi : iIndepFun v μ) (hBv : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ v k ω) μ) :
    (vasicekYieldModel κ θ θ' σ r₀ Δ τ R).IsSolution
      (fun k ω ↦ toLp 2 fun _ ↦ gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B (k * Δ) ω)
      (fun k ω ↦ toLp 2 (fun i ↦ -Real.log (vasicekBondPrice hW hWm θ' σ hκ (τ i)
        (gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B ((k + 1 : ℕ) * Δ) ω)) / τ i) + v k ω)
      (fun k ω ↦ toLp 2 fun _ ↦ vasicekStepNoise κ σ B Δ k ω) v μ := by
  have hr0 (ω : Ω) : gaussRatePath (fun _ ↦ κ * θ) κ σ r₀ B ((0 : ℕ) * Δ) ω = r₀ := by
    simp [gaussRatePath, HullWhite.deterministic_const _ _ _ _ hκ.ne', vasicekSDEMean,
      expWienerIntegral]
  have hm {m : MeasurableSpace Ω} (h : ∀ s, Measurable[m] (B s)) (k : ℕ) :
      Measurable[m] (vasicekStepNoise κ σ B Δ k) :=
    ((measurable_expWienerIntegral (fun s _ ↦ h s) hBc κ σ).sub
      (measurable_expWienerIntegral (fun s _ ↦ h s) hBc κ σ)).const_mul _
  have hNm := hm hBm
  have hw (t : ℕ) : IndepFun (fun ω (j : Fin t) ↦ vasicekStepNoise κ σ B Δ j ω)
      (vasicekStepNoise κ σ B Δ t) μ :=
    (indepFun_vasicekStepNoise hB hBm hBc hκ σ Δ t).comp
      (φ := fun (h : Fin (t + 1) → ℝ) (j : Fin t) ↦ Real.exp (-(κ * ((j + 1 : ℕ) * Δ : ℝ≥0)))
        * (h j.succ - h j.castSucc)) (by fun_prop) measurable_id
  have hNv : IndepFun (fun ω (j : ℕ) ↦ vasicekStepNoise κ σ B Δ j ω) (fun ω k ↦ v k ω) μ := by
    rw [IndepFun_iff_Indep] at hBv ⊢
    refine indep_of_indep_of_le_left hBv (Measurable.comap_le ?_)
    exact @Measurable.of_eval _ _ _ (_) _ _ fun j ↦ hm (fun s ↦
      (measurable_pi_apply s).comp (comap_measurable _)) j
  have hvv (t : ℕ) : IndepFun (fun ω (j : Fin t) ↦ v j ω) (v t) μ := by
    have h := hvi.indepFun_finset (Finset.range t) {t} (by simp) hvm
    exact h.comp (φ := fun (h : Finset.range t → EuclideanSpace ℝ ι) (j : Fin t) ↦ h ⟨j, by simp⟩)
      (ψ := fun h : ({t} : Finset ℕ) → EuclideanSpace ℝ ι ↦ h ⟨t, by simp⟩)
      (by fun_prop) (by fun_prop)
  refine ⟨fun k ω ↦ ?_, fun k ω ↦ ?_, ?_, fun k ↦ ?_, hv, fun t ↦ ?_, fun t ↦ ?_⟩
  · ext
    rw [gaussRatePath_succ_mul θ σ r₀ hκ.ne']
    simp [vasicekYieldModel, mulVec, dotProduct]
  · congr 1
    ext i
    simp [vasicekYieldModel, mulVec, dotProduct,
      neg_log_vasicekBondPrice_div hW hWm θ' σ hκ (hτ i).le]
  · have h := hasLaw_toLp_unit (μ := μ) (X := fun _ ↦ r₀) (m := r₀) (q := 0)
      ⟨by fun_prop, by simp⟩
    simp only [hr0]
    convert h using 2 <;> (ext; rfl)
  · have h := hasLaw_toLp_unit (hasLaw_vasicekStepNoise hB hBm hBc hκ σ Δ k)
    rw [Real.coe_toNNReal _ (vasicekSDEVariance_nonneg σ κ Δ.coe_nonneg)] at h
    exact h
  · have h := indepFun_prodMk_left (X := fun ω (j : Fin t) ↦ v j ω)
      (Y := fun ω (j : Fin t) ↦ vasicekStepNoise κ σ B Δ j ω) (Z := vasicekStepNoise κ σ B Δ t)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (hNv.symm.comp (φ := fun (h : ℕ → EuclideanSpace ℝ ι) (j : Fin t) ↦ h j)
        (ψ := fun h : ℕ → ℝ ↦ (fun j : Fin t ↦ h j, h t))
        (by fun_prop) (by fun_prop)) (hw t)
    simp only [hr0]
    exact h.comp
      (φ := fun p : (Fin t → EuclideanSpace ℝ ι) × (Fin t → ℝ) ↦
        ((toLp 2 fun _ ↦ r₀ : EuclideanSpace ℝ Unit),
      fun j : Fin t ↦ ((toLp 2 fun _ ↦ p.2 j : EuclideanSpace ℝ Unit), p.1 j)))
      (ψ := fun z : ℝ ↦ (toLp 2 fun _ ↦ z : EuclideanSpace ℝ Unit)) (by fun_prop) (by fun_prop)
  · have h := indepFun_prodMk_left (X := fun ω (j : Fin (t + 1)) ↦ vasicekStepNoise κ σ B Δ j ω)
      (Y := fun ω (j : Fin t) ↦ v j ω) (Z := v t)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (hNv.comp (φ := fun (h : ℕ → ℝ) (j : Fin (t + 1)) ↦ h j)
        (ψ := fun h : ℕ → EuclideanSpace ℝ ι ↦ (fun j : Fin t ↦ h j, h t))
        (by fun_prop) (by fun_prop)) (hvv t)
    simp only [hr0]
    exact h.comp
      (φ := fun p : (Fin (t + 1) → ℝ) × (Fin t → EuclideanSpace ℝ ι) ↦
        (((toLp 2 fun _ ↦ r₀ : EuclideanSpace ℝ Unit),
      fun j : Fin t ↦ ((toLp 2 fun _ ↦ p.1 j.castSucc : EuclideanSpace ℝ Unit), p.2 j)),
        (toLp 2 fun _ ↦ p.1 (Fin.last t) : EuclideanSpace ℝ Unit))) (by fun_prop) measurable_id

end MathFinLib.Rates

/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.MertonPortfolio
public import MathFinLib.Pricing.Numeraire
public import MathFinLib.Pricing.SelfFinancingNumeraire
public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess
public import MathFinLib.Probability.Brownian.SDE.LinearEquation
public import MathFinLib.Probability.Brownian.GeometricBrownianMotion
public import MathFinLib.Probability.Brownian.Girsanov.ConstantDensity
public import MathFinLib.Probability.Martingales.StochasticIntegral

/-!
# The log-optimal portfolio as numéraire in continuous time

**An Itô market.** Finitely many assets `dSⁱ = Sⁱ (aⁱ dt + ∑ⱼ σⁱʲ dBʲ)`, a short rate `ρ` and a
market price of risk `θ`, which is a solution of `∑ⱼ σⁱʲ θʲ = aⁱ - ρ` for every asset. The bank
account is the asset with `a = ρ` and `σ = 0`. Let `N > 0` solve
`dN = N ((ρ + ∑ⱼ (θʲ)²) dt + ∑ⱼ θʲ dBʲ)`. Then no asset has a drift in units of `N`, and so no
self-financing wealth has one. A nonnegative self-financing wealth divided by `N` is a
supermartingale if its initial value in units of `N` is integrable. If it starts from the capital of
`N` and is positive at the horizon, its expected logarithm there is at most that of `N`, both
logarithms being integrable. So `N` is log-optimal when it is itself such a wealth.

In the results on this market the Brownian motions have continuous paths, and all of them but
`isSelfFinancingPortfolio_numeraire` ask that the null events are known at time zero.

`N` exists for predictable `ρ` and `θ`, `ρ` integrable and `θ` square integrable in time. It is the
wealth of a portfolio when `θ` is a combination `θʲ = ∑ᵢ πⁱ σⁱʲ` of the volatilities: hold the
fraction `πⁱ` of the wealth in asset `i` and the rest in the bank. In an incomplete market other
solutions `θ` exist. Their `N` is a positive process with the same supermartingale property, but
need not be a traded wealth.

**The Black–Scholes market.** Here `θ = (m - r) / σ` and `N` is the wealth of the constant fraction
`(m - r) / σ²`. The bank account and the stock divided by `N` are martingales under the physical
measure, and the measure with numéraire `N` is the physical measure.

## Main results

* `div_driftless`, `wealth_div_driftless`: an asset and a self-financing wealth in units of `N` have
  no drift.
* `exists_isLocalMartingale_wealth_div`, `exists_supermartingale_wealth_div`: the wealth in units of
  `N` is a local martingale, and a supermartingale if it is nonnegative with an integrable initial
  value.
* `integral_log_wealth_le`: a nonnegative wealth from the initial capital of `N`, positive at the
  horizon, has at most the expected logarithm of `N`, if both logarithms are integrable.
* `exists_numeraire`, `isSelfFinancingPortfolio_numeraire`: existence of `N`, and the portfolio
  whose wealth it is.
* `fractionWealth_mertonFraction_eq`, `hasItoDifferential_fractionWealth`: in the Black–Scholes
  market the wealth of the fraction `(m - r) / σ²` from `w > 0` is such an `N`, for continuous
  Brownian paths.
* `martingale_bank_div_fractionWealth`, `martingale_stock_div_fractionWealth`,
  `numeraireMeasure_fractionWealth_eq`: the numéraire property there.

## References

* [J. B. Long, *The numeraire portfolio*][Long1990]
* [C. Kardaras and E. Platen, *Minimizing the expected market time to reach a certain wealth
  level*][KardarasPlaten2010], Proposition 4.1, equation (4.2): in discounted units the logarithm of
  the numéraire portfolio is `½ ∫ |λ|² dt + ∫ λ dW`.
* [J. Mancin and W. J. Runggaldier, *On the existence of martingale measures in jump diffusion
  market models*][MancinRunggaldier2014], Proposition 3.11 and its proof: a portfolio in
  units of the growth optimal one is a nonnegative local martingale, hence a supermartingale.

## Tags

numéraire portfolio, log-optimal portfolio, growth-optimal portfolio, market price of risk,
supermartingale deflator, change of numéraire, MSC 91G10, MSC 60G44, JEL G11
-/

@[expose] public section

noncomputable section

namespace MathFinLib.LogOptimalNumeraire

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto MathFinLib.ContinuousMarket
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-! ### An Itô market -/

section ItoMarket

variable {J ι : Type*} [Fintype J] [Fintype ι] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {S a φ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ} {ρ N : ℝ≥0 → Ω → ℝ} {θ : J → ℝ≥0 → Ω → ℝ}
  (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
  (hN : HasItoDifferential hB T N (fun s ω ↦ N s ω * (ρ s ω + ∑ j, θ j s ω ^ 2))
    fun j s ω ↦ N s ω * θ j s ω)
include hBc h0 hN

/-- **An asset in units of `N` has no drift.** Let `dX = X (α dt + ∑ⱼ ηʲ dBʲ)` and
`dN = N ((ρ + ∑ⱼ (θʲ)²) dt + ∑ⱼ θʲ dBʲ)`, with `N` almost surely without zeros on `[0, T]`. If
`θ` is a market price of risk for `X`, that is `∑ⱼ ηʲ θʲ = α - ρ`, then
`d(X/N) = ∑ⱼ (X/N) (ηʲ - θʲ) dBʲ`. -/
theorem div_driftless {X α : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
    (hX : HasItoDifferential hB T X (fun s ω ↦ X s ω * α s ω) fun j s ω ↦ X s ω * η j s ω)
    (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0)
    (hθ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, η j s ω * θ j s ω = α s ω - ρ s ω) :
    HasItoDifferential hB T (fun t ω ↦ X t ω / N t ω) (fun _ _ ↦ 0)
      fun j s ω ↦ X s ω / N s ω * (η j s ω - θ j s ω) := by
  refine (hX.div hBc h0 hN hN0).congr (ae_of_all _ fun _ _ _ ↦ rfl) ?_ fun j ↦ ?_
  · filter_upwards [hN0, hθ] with ω h1 h2
    filter_upwards [ae_restrict_mem measurableSet_Ioc, h2] with s hs h3
    have hNs := h1 s hs.2
    have h4 (j : J) : (X s ω / N s ω * (N s ω * θ j s ω) - X s ω * η j s ω) * (N s ω * θ j s ω)
        = X s ω * N s ω * (θ j s ω ^ 2 - η j s ω * θ j s ω) := by
      field_simp
    simp only [h4, ← Finset.mul_sum, Finset.sum_sub_distrib, h3]
    field_simp
    ring
  · filter_upwards [hN0] with ω h1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hNs := h1 s hs.2
    field_simp

variable (hS : ∀ i, HasItoDifferential hB T (S i) (fun s ω ↦ S i s ω * a i s ω)
    fun j s ω ↦ S i s ω * σ i j s ω)
  (hθ : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, σ i j s ω * θ j s ω = a i s ω - ρ s ω)
  (hφ : IsSelfFinancingPortfolio hB T S φ)
include hS hθ hφ

/-- **A self-financing wealth in units of `N` has no drift.** The holdings are self-financing in
the prices `Sⁱ / N` as well (`isSelfFinancingPortfolio_div_iff`), and those have no drift
(`div_driftless`). Neither `σ`, `a` nor `θ` is assumed bounded. -/
theorem wealth_div_driftless (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0) :
    HasItoDifferential hB T (fun t ω ↦ (∑ i, φ i t ω * S i t ω) / N t ω) (fun _ _ ↦ 0)
      fun j s ω ↦ ∑ i, φ i s ω * (S i s ω / N s ω * (σ i j s ω - θ j s ω)) := by
  refine ((isSelfFinancingPortfolio_iff hBc fun i ↦ div_driftless hBc h0 hN (hS i) hN0 (hθ i)).1
    ((isSelfFinancingPortfolio_div_iff hBc h0 hN hN0).2 hφ)).2.congr
    (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  simp only [Finset.sum_div, mul_div_assoc]

/-- **A self-financing wealth in units of `N` is a local martingale.** Almost surely the ratio,
stopped at the horizon, agrees at all times with a continuous adapted local martingale. -/
theorem exists_isLocalMartingale_wealth_div (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, N t ω ≠ 0) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsLocalMartingale Y ℱ μ ∧ StronglyAdapted ℱ Y ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t, (∑ i, φ i (min t T) ω * S i (min t T) ω) / N (min t T) ω = Y t ω := by
  have hd := wealth_div_driftless hBc h0 hN hS hθ hφ hN0
  obtain ⟨Z, hZa, hZc, hZe⟩ := hd.exists_version hBc h0
  have hdZ := hd.congr (hZe.mono fun ω h t ht ↦ (h t ht).symm)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  have hM := (hdZ.isLocalMartingale_iff h0 hBc hZa hZc).2
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
  have hY := isLocalMartingale_add (isLocalMartingale_const (hZa 0)) hM
  simp only [add_sub_cancel] at hY
  exact ⟨fun t ↦ Z (min t T), hY, fun t ↦ (hZa _).mono (ℱ.mono (min_le_left t T)),
    fun ω ↦ (hZc ω).comp (continuous_id.min continuous_const),
    hZe.mono fun ω h t ↦ (h _ (min_le_right t T)).symm⟩

/-- **The numéraire property.** A self-financing wealth which is nonnegative up to the horizon, with
an integrable initial value in units of `N > 0`, is a supermartingale in units of `N`: the local
martingale of `exists_isLocalMartingale_wealth_div` is one. -/
theorem exists_supermartingale_wealth_div (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < N t ω)
    (hV : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ ∑ i, φ i t ω * S i t ω)
    (hi : Integrable (fun ω ↦ (∑ i, φ i 0 ω * S i 0 ω) / N 0 ω) μ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsLocalMartingale Y ℱ μ ∧ Supermartingale Y ℱ μ ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t, (∑ i, φ i (min t T) ω * S i (min t T) ω) / N (min t T) ω = Y t ω := by
  obtain ⟨Y, hY, hYa, hYc, he⟩ := exists_isLocalMartingale_wealth_div hBc h0 hN hS hθ hφ
    (hN0.mono fun ω h t ht ↦ (h t ht).ne')
  refine ⟨Y, hY, supermartingale_of_isLocalMartingale_of_integrable_le hY hYa (hi.congr ?_)
    fun _ ↦ ⟨fun _ ↦ 0, integrable_zero _ _ _, ?_⟩, hYc, he⟩
  · filter_upwards [he] with ω h
    simpa using h 0
  · filter_upwards [he, hN0, hV] with ω h1 h2 h3 t _
    rw [← h1 t]
    exact div_nonneg (h3 _ (min_le_right t T)) (h2 _ (min_le_right t T)).le

/-- **No wealth has a greater expected logarithm than `N`.** A nonnegative self-financing wealth
that starts from the value of `N` and is positive at the horizon has at most the expected logarithm
of `N` there, both logarithms being integrable. So `N` is log-optimal when it is a wealth, as in
`isSelfFinancingPortfolio_numeraire`. Indeed `E (V_T / N_T) ≤ 1` and `log x ≤ x - 1`. -/
theorem integral_log_wealth_le (hN0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < N t ω)
    (hV : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ ∑ i, φ i t ω * S i t ω)
    (hV0 : ∀ᵐ ω ∂μ, ∑ i, φ i 0 ω * S i 0 ω = N 0 ω)
    (hVT : ∀ᵐ ω ∂μ, 0 < ∑ i, φ i T ω * S i T ω)
    (hVi : Integrable (fun ω ↦ Real.log (∑ i, φ i T ω * S i T ω)) μ)
    (hNi : Integrable (fun ω ↦ Real.log (N T ω)) μ) :
    ∫ ω, Real.log (∑ i, φ i T ω * S i T ω) ∂μ ≤ ∫ ω, Real.log (N T ω) ∂μ := by
  have h1 : (fun ω ↦ (∑ i, φ i 0 ω * S i 0 ω) / N 0 ω) =ᵐ[μ] fun _ ↦ 1 := by
    filter_upwards [hV0, hN0] with ω h1 h2
    rw [h1, div_self (h2 0 zero_le).ne']
  obtain ⟨Y, -, hY, -, he⟩ := exists_supermartingale_wealth_div hBc h0 hN hS hθ hφ hN0 hV
    ((integrable_congr h1).2 (integrable_const 1))
  have h2 : ∫ ω, Y T ω ∂μ ≤ 1 := by
    have h := hY.setIntegral_le (zero_le : 0 ≤ T) MeasurableSet.univ
    have h3 : Y 0 =ᵐ[μ] fun _ ↦ 1 := by
      filter_upwards [he, h1] with ω h4 h5
      simpa using (h4 0).symm.trans (by simpa using h5)
    simpa [setIntegral_univ, integral_congr_ae h3] using h
  have h3 : ∫ ω, (Real.log (∑ i, φ i T ω * S i T ω) - Real.log (N T ω)) ∂μ
      ≤ ∫ ω, (Y T ω - 1) ∂μ := by
    refine integral_mono_ae (hVi.sub hNi) ((hY.integrable T).sub (integrable_const 1)) ?_
    filter_upwards [he, hN0, hVT] with ω h4 h5 h6
    have h7 := h4 T
    rw [min_self] at h7
    simp only [← h7]
    rw [← Real.log_div h6.ne' (h5 T le_rfl).ne']
    exact Real.log_le_sub_one_of_pos (div_pos h6 (h5 T le_rfl))
  rw [integral_sub hVi hNi, integral_sub (hY.integrable T) (integrable_const 1)] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

omit hS hθ hφ

omit h0 in
/-- **The portfolio whose wealth is `N`.** Let `dβ = ρ β dt` be a bank account and let the market
price of risk be a combination of the volatilities, `θʲ = ∑ᵢ πⁱ σⁱʲ`. Hold the fraction `πⁱ` of the
value `N` in asset `i`, which is `πⁱ N / Sⁱ` units, and the rest in the account. If `β` and the
prices have no zeros and `β`, the prices, `N` and `π` are predictable, then these holdings are
self-financing and worth `N`. -/
theorem isSelfFinancingPortfolio_numeraire {β : ℝ≥0 → Ω → ℝ} {π : ι → ℝ≥0 → Ω → ℝ}
    (hβ : HasItoDifferential hB T β (fun s ω ↦ ρ s ω * β s ω) fun _ _ _ ↦ 0)
    (hS : ∀ i, HasItoDifferential hB T (S i) (fun s ω ↦ S i s ω * a i s ω)
      fun j s ω ↦ S i s ω * σ i j s ω)
    (hθ : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, σ i j s ω * θ j s ω = a i s ω - ρ s ω)
    (hπ : ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ i, π i s ω * σ i j s ω = θ j s ω)
    (hβ0 : ∀ t ω, β t ω ≠ 0) (hS0 : ∀ i t ω, S i t ω ≠ 0) (hβp : IsStronglyPredictable ℱ β)
    (hSp : ∀ i, IsStronglyPredictable ℱ (S i)) (hNp : IsStronglyPredictable ℱ N)
    (hπp : ∀ i, IsStronglyPredictable ℱ (π i)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim β S)
        (fun k ↦ k.elim (fun t ω ↦ (1 - ∑ i, π i t ω) * N t ω / β t ω)
          fun i t ω ↦ π i t ω * N t ω / S i t ω) ∧
      ∀ t ω, (1 - ∑ i, π i t ω) * N t ω / β t ω * β t ω
        + ∑ i, π i t ω * N t ω / S i t ω * S i t ω = N t ω := by
  have hsum (t : ℝ≥0) (ω : Ω) : ∑ i, π i t ω * N t ω / S i t ω * S i t ω
      = (∑ i, π i t ω) * N t ω := by
    simp only [div_mul_cancel₀ _ (hS0 _ t ω), Finset.sum_mul]
  refine ⟨?_, fun t ω ↦ by rw [hsum, div_mul_cancel₀ _ (hβ0 t ω)]; ring⟩
  have hp (i : ι) : IsStronglyPredictable ℱ fun t ω ↦ π i t ω * N t ω / S i t ω :=
    ((hπp i).mul hNp).div (hSp i)
  have hbank : (fun t ω ↦ (N t ω - ∑ i, π i t ω * N t ω / S i t ω * S i t ω) / β t ω)
      = fun t ω ↦ (1 - ∑ i, π i t ω) * N t ω / β t ω := by
    funext t ω
    rw [hsum]
    ring
  have hbp : IsStronglyPredictable ℱ fun t ω ↦ (1 - ∑ i, π i t ω) * N t ω / β t ω :=
    ((stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ hπp i)).mul
      hNp).div hβp
  rw [← hbank] at hbp ⊢
  refine (isSelfFinancingPortfolio_residual_iff hBc hβ hβ0 hS).2 ⟨⟨hbp, hp⟩, hN.congr
    (ae_of_all _ fun _ _ _ ↦ rfl) ?_ fun j ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 hθ, ae_all_iff.2 hπ] with ω h1 h2
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with s h3 h4
    have h5 (i : ι) : π i s ω * N s ω / S i s ω * (S i s ω * a i s ω)
        = N s ω * (π i s ω * (∑ j, σ i j s ω * θ j s ω) + π i s ω * ρ s ω) := by
      rw [h3 i]
      have := hS0 i s ω
      field_simp
      ring
    have h6 : ∑ i, π i s ω * ∑ j, σ i j s ω * θ j s ω = ∑ j, θ j s ω ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq]
      nth_rw 2 [← h4 j]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    simp only [h5, ← Finset.mul_sum, Finset.sum_add_distrib, h6, ← Finset.sum_mul]
    ring
  · filter_upwards [hπ j] with ω h1
    filter_upwards [h1] with s h2
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hS0 i s ω
    field_simp

omit hN

/-- **`N` exists.** For a predictable rate that is integrable in time and a predictable `θ` that is
square integrable in time, bounded predictable processes for example, there is a positive continuous
adapted solution of
`dN = N ((ρ + ∑ⱼ (θʲ)²) dt + ∑ⱼ θʲ dBʲ)` from every `w > 0`. The proof takes
`w exp(∫ (ρ + ½ ∑ⱼ (θʲ)²) dt + ∑ⱼ ∫ θʲ dBʲ)`. -/
theorem exists_numeraire (hB : IsBrownianFamily B ℱ μ) (hρ : PredictableMemLp ℱ μ T 1 ρ)
    (hθ : ∀ j, PredictableMemLp ℱ μ T 2 (θ j)) {w : ℝ} (hw : 0 < w) :
    ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ N ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      (∀ t ω, 0 < N t ω) ∧ (∀ᵐ ω ∂μ, N 0 ω = w) ∧
      HasItoDifferential hB T N (fun s ω ↦ N s ω * (ρ s ω + ∑ j, θ j s ω ^ 2))
        fun j s ω ↦ N s ω * θ j s ω := by
  choose θ' hθ' hθe using fun j ↦ (hθ j).exists_pathwiseSquareIntegrable
  have hℓ : PredictableMemLp ℱ μ T 1 fun s ω ↦ ρ s ω + 1 / 2 * ∑ j, θ j s ω * θ j s ω :=
    hρ.add ((PredictableMemLp.sum _ fun j ↦ (hθ j).mul (hθ j)).const_mul _)
  have hL : HasItoDifferential hB T (fun t ω ↦ 0
      + driftPath (fun s ω ↦ ρ s ω + 1 / 2 * ∑ j, θ j s ω * θ j s ω) t ω
      + ∑ j, localItoMod (hB.filtered j) (hθ' j) t ω) _ θ :=
    .of_eq (x := fun _ ↦ 0) measurable_const hℓ hθ' hθe (ae_of_all _ fun _ _ _ ↦ rfl)
  obtain ⟨L, hLa, hLc, hLe⟩ := hL.exists_version hBc h0
  have hL' : HasItoDifferential hB T L
      (fun s ω ↦ (ρ s ω + ∑ j, θ j s ω ^ 2) - 1 / 2 * ∑ j, θ j s ω ^ 2) θ :=
    hL.congr (hLe.mono fun ω h t ht ↦ (h t ht).symm)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp only [← sq]; ring)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  refine ⟨fun t ω ↦ w * Real.exp (L t ω),
    fun t ↦ (Real.continuous_exp.comp_stronglyMeasurable (hLa t)).const_mul w,
    fun ω ↦ continuous_const.mul (Real.continuous_exp.comp (hLc ω)),
    fun t ω ↦ by positivity, ?_, by
      simpa only [mul_comm] using hL'.mul_exp hBc h0 (ξ := fun _ ↦ w) measurable_const⟩
  filter_upwards [hLe, ae_all_iff.2 fun j ↦
    localItoMod_zero_ae (hB.filtered j) (hBc j) (hθ' j)] with ω h1 h2
  rw [h1 0 zero_le, Finset.sum_eq_zero fun j _ ↦ h2 j]
  simp [driftPath]

end ItoMarket

/-! ### The Black–Scholes market -/

section BlackScholes

open MertonPortfolio

variable {W : ℝ≥0 → Ω → ℝ} {r m σ w : ℝ}

omit mΩ in
/-- The wealth of the fraction `(m - r) / σ²` in terms of the market price of risk
`θ = (m - r) / σ`: it is `w exp((r + θ²/2) t + θ (W_t - W_0))`. -/
theorem fractionWealth_mertonFraction_eq (hσ : σ ≠ 0) (t : ℝ≥0) (ω : Ω) :
    fractionWealth r m σ 0 w W (mertonFraction r m σ 1) t ω
      = w * Real.exp ((r + ((m - r) / σ) ^ 2 / 2) * t + (m - r) / σ * (W t ω - W 0 ω)) := by
  simp only [fractionWealth, mertonFraction, min_eq_right zero_le, tsub_zero]
  congr 2
  field_simp
  ring

/-- **The wealth of the fraction `(m - r) / σ²` solves the equation of `N`**, on the filtration with
the null sets added: `dN = N ((r + θ²) dt + θ dW)` with `θ = (m - r) / σ`. The Brownian motion has
continuous paths. For `w > 0` the wealth is positive, and the results on Itô markets apply to it. -/
theorem hasItoDifferential_fractionWealth (hB : IsFilteredPreBrownian W ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) :
    HasItoDifferential ((IsBrownianFamily.singleton hB).nullAugmentation (μ := μ)) T
      (fractionWealth r m σ 0 w W (mertonFraction r m σ 1))
      (fun s ω ↦ fractionWealth r m σ 0 w W (mertonFraction r m σ 1) s ω
        * (r + ∑ _j : Unit, ((m - r) / σ) ^ 2))
      fun _ s ω ↦ fractionWealth r m σ 0 w W (mertonFraction r m σ 1) s ω * ((m - r) / σ) := by
  have h := ((HasItoDifferential.drift_add_brownian
    ((IsBrownianFamily.singleton hB).nullAugmentation (μ := μ)) (fun _ ↦ hBc) T
    (r + ((m - r) / σ) ^ 2 / 2) fun _ ↦ (m - r) / σ).congr
      (b := fun _ _ ↦ (r + ∑ _j : Unit, ((m - r) / σ) ^ 2)
        - 1 / 2 * ∑ _j : Unit, ((m - r) / σ) ^ 2)
      (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp only [Fintype.sum_unique]; ring)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl).mul_exp (fun _ ↦ hBc) le_sup_right
    (ξ := fun _ ↦ w) measurable_const
  have h1 : ∀ᵐ ω ∂μ, ∀ t, w * Real.exp ((r + ((m - r) / σ) ^ 2 / 2) * t
      + ∑ _j : Unit, (m - r) / σ * W t ω)
      = fractionWealth r m σ 0 w W (mertonFraction r m σ 1) t ω := by
    filter_upwards [(IsBrownianFamily.singleton hB).ae_zero_eq_zero] with ω hω t
    rw [fractionWealth_mertonFraction_eq hσ, hω (), sub_zero, Fintype.sum_unique]
  refine h.congr (h1.mono fun ω h t _ ↦ h t) (h1.mono fun ω h ↦ ae_of_all _ fun s ↦ ?_)
    fun _ ↦ h1.mono fun ω h ↦ ae_of_all _ fun s ↦ ?_
  · rw [← h s, mul_comm]
  · rw [← h s, mul_comm]

omit [IsProbabilityMeasure μ] in
private theorem stronglyAdapted_fractionWealth (hB : IsFilteredPreBrownian W ℱ μ) (π : ℝ) :
    StronglyAdapted ℱ (fractionWealth r m σ 0 w W π) := fun t ↦
  (Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.add
    (((hB.stronglyAdapted t).sub ((hB.stronglyAdapted _).mono (ℱ.mono (min_le_left t 0)))).const_mul
      _))).const_mul w

/-- **The bank account in units of the log-optimal wealth is a martingale under the physical
measure.** For `w > 0` and `θ = (m - r) / σ` the ratio is `w⁻¹ exp(-θ W_t - θ² t / 2)`. The sign of
`σ` and the size of the fraction are free. At `w = 0` the wealth is zero and so is the ratio, by
the convention `x / 0 = 0`: the statement then says nothing about a market. -/
theorem martingale_bank_div_fractionWealth (hB : IsFilteredPreBrownian W ℱ μ)
    (hσ : σ ≠ 0) : Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (r * t)
      / fractionWealth r m σ 0 w W (mertonFraction r m σ 1) t ω) ℱ μ := by
  refine ((hB.waldExponential_isMartingale (-((m - r) / σ))).smul w⁻¹).congr
    (fun t ↦ stronglyMeasurable_const.div (stronglyAdapted_fractionWealth hB _ t)) fun t ↦ ?_
  filter_upwards [(IsBrownianFamily.singleton hB).ae_zero_eq_zero] with ω hω
  rw [fractionWealth_mertonFraction_eq hσ, hω (), div_mul_eq_div_div_swap, ← Real.exp_sub,
    div_eq_inv_mul (Real.exp _) w, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  ring

/-- **The stock in units of the log-optimal wealth is a martingale under the physical measure.**
For `w > 0` and `θ = (m - r) / σ` the ratio is `(S₀ / w) exp((σ - θ) W_t - (σ - θ)² t / 2)`.
At `w = 0` the ratio is zero by convention, as for the bank account. -/
theorem martingale_stock_div_fractionWealth (hB : IsFilteredPreBrownian W ℱ μ) (hσ : σ ≠ 0)
    (S₀ : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ gbmValue S₀ m σ t (W t ω)
      / fractionWealth r m σ 0 w W (mertonFraction r m σ 1) t ω) ℱ μ := by
  refine ((hB.waldExponential_isMartingale (σ - (m - r) / σ)).smul (S₀ / w)).congr
    (fun t ↦ ((Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.add
      ((hB.stronglyAdapted t).const_mul σ))).const_mul S₀).div
      (stronglyAdapted_fractionWealth hB _ t)) fun t ↦ ?_
  filter_upwards [(IsBrownianFamily.singleton hB).ae_zero_eq_zero] with ω hω
  rw [fractionWealth_mertonFraction_eq hσ, hω (), gbmValue, mul_div_mul_comm, ← Real.exp_sub,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  field_simp
  ring

/-- **The measure with the log-optimal wealth as numéraire is the physical measure.** Start from
the Girsanov measure of `θ = (m - r) / σ` on `[0, T]`, the pricing measure of the bank account
`e^{rt}`. Changing the numéraire from the bank account to the wealth `N` has the density
`N_T / (w e^{rT})`, and this is the reciprocal of the Girsanov density. -/
theorem numeraireMeasure_fractionWealth_eq (hB : IsFilteredPreBrownian W ℱ μ) (hσ : σ ≠ 0)
    (hw : 0 < w) (T : ℝ≥0) :
    numeraireMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal
        (ZTpred hB T (isStronglyPredictable_const ((m - r) / σ)) (fun _ _ ↦ le_rfl) ω))
      (fun _ ↦ Real.exp (r * T)) (fractionWealth r m σ 0 w W (mertonFraction r m σ 1) T) 1 w
      = μ := by
  have hN : Measurable (fractionWealth r m σ 0 w W (mertonFraction r m σ 1) T) :=
    ((stronglyAdapted_fractionWealth hB _ T).mono (Filtration.le _ T)).measurable
  have hg : Measurable (numeraireDensity (fun _ : Ω ↦ Real.exp (r * T))
      (fractionWealth r m σ 0 w W (mertonFraction r m σ 1) T) 1 w) :=
    ((hN.mul_const 1).div_const _).ennreal_ofReal
  have hZ : (fun ω ↦ ENNReal.ofReal (ZTpred hB T (isStronglyPredictable_const ((m - r) / σ))
      (fun _ _ ↦ le_rfl) ω)) =ᵐ[μ] fun ω ↦ ENNReal.ofReal
        (Real.exp (-((m - r) / σ) * W T ω - ((m - r) / σ) ^ 2 * T / 2)) :=
    (ZTpred_const_ae_eq hB ((m - r) / σ) T).fun_comp ENNReal.ofReal
  have he : Measurable fun ω ↦ ENNReal.ofReal
      (Real.exp (-((m - r) / σ) * W T ω - ((m - r) / σ) ^ 2 * T / 2)) :=
    ((((hB.stronglyAdapted T).mono (ℱ.le T)).measurable.const_mul _).sub_const _).exp.ennreal_ofReal
  rw [numeraireMeasure, withDensity_congr_ae hZ,
    ← withDensity_mul _ he hg]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [(IsBrownianFamily.singleton hB).ae_zero_eq_zero] with ω hω
  rw [Pi.mul_apply, numeraireDensity, fractionWealth_mertonFraction_eq hσ, hω (), mul_one,
    mul_div_mul_left _ _ hw.ne', ← Real.exp_sub, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, Pi.one_apply, ← ENNReal.ofReal_one, ← Real.exp_zero]
  congr 2
  ring

end BlackScholes

end MathFinLib.LogOptimalNumeraire

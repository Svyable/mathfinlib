/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.MertonPortfolio
public import MathFinLib.Probability.Brownian.Girsanov.ConstantDensity
public import MathFinLib.Pricing.Numeraire
public import MathFinLib.Probability.Martingales.StochasticIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace

/-!
# The log-optimal portfolio as numéraire in continuous time

The Merton fraction `(m - r) / σ²` maximises expected log utility among the strategies of the
Black–Scholes market (`MertonPortfolio.isGreatest_integral_log`). Its wealth `N` is a numéraire in
a second sense: quoted in units of `N`, the traded prices drift by nothing under the physical
measure. The market price of risk is `θ = (m - r) / σ`, the bank account `e^{rt}`, and the stock
`S₀ exp((m - σ²/2) t + σ W_t)` for a physical Brownian motion `W`. Then

* `e^{rt} / N = w⁻¹ exp(−θW − θ²t/2)` and `S / N = (S₀/w) exp((σ − θ)W − (σ − θ)²t/2)` are
  martingales under the physical measure (both quotients are Wald exponentials of `W`);
* `dN = N((r + θ²) dt + θ dW)`: the wealth carries the bank rate plus half the squared market
  price of risk, the form of the growth-optimal portfolio of an Itô market;
* the numéraire measure of the Girsanov measure at the numéraire `N` **is** the physical measure:
  `numeraireMeasure Q (e^{rT}) (N_T) 1 w = μ` for `Q = Z_T μ`, `Z_T = exp(−θW_T − θ²T/2)`.
  Combined with the Girsanov martingale measure, the same prices are martingales in the bank unit
  under `Q` and in units of the log-optimal wealth under `μ`.

For an Itô market — a stock with `dS = S(m̃ dt + σ̃ dW)`, the bank account `e^{rt}`, and a
bounded predictable market price of risk `θ = (m̃ - r)/σ̃` — every self-financing wealth `V`
deflated by a positive wealth `N` with `dN = N((r + θ²) dt + θ dW)` satisfies
`d(V/N) = (V/N)((φ σ̃ - ψ (bank/N) σ̃/...) ...` drift-free: the quotient `V/N` is a nonnegative
local martingale, hence a supermartingale. This is the numéraire property: `1/N` deflates every
admissible wealth to a supermartingale, so no admissible wealth outgrows the log-optimal one in
the long run. The Black–Scholes market of the first part instantiates the hypotheses.

## Main definitions

* `MathFinLib.LogOptimalNumeraire.bankAccount`: the bank account `e^{rt}`.
* `MathFinLib.LogOptimalNumeraire.logOptimalWealth`: the wealth of the log-optimal fraction.
* `MathFinLib.LogOptimalNumeraire.logOptimalNoise`: the noise coefficient `θ N` of its differential.

## Main results

* `MathFinLib.LogOptimalNumeraire.bankAccount_div_logOptimalWealth_isMartingale`:
  `e^{rt}/N` is a physical-measure martingale.
* `MathFinLib.LogOptimalNumeraire.stock_div_logOptimalWealth_isMartingale`:
  `S/N` is a physical-measure martingale.
* `MathFinLib.LogOptimalNumeraire.logOptimalWealth_hasItoDifferential`:
  `dN = N((r + θ²) dt + θ dW)`.
* `MathFinLib.LogOptimalNumeraire.numeraireMeasure_logOptimalWealth_eq`:
  the numéraire measure of the Girsanov measure at `N` is the physical measure.
* `MathFinLib.LogOptimalNumeraire.bank_div_isLocalMartingale`,
  `MathFinLib.LogOptimalNumeraire.stock_div_isLocalMartingale`: the deflated prices are local
  martingales of a general Itô market.
* `MathFinLib.LogOptimalNumeraire.wealth_div_isLocalMartingale`,
  `MathFinLib.LogOptimalNumeraire.wealth_div_isSupermartingale`: every self-financing wealth
  deflated by `N` is a local martingale, and a nonnegative one is a supermartingale.

## References

* [C. Kardaras and E. Platen, *Minimizing the expected market time to reach a certain wealth
  level*][KardarasPlaten2009], Proposition 4.1, equation (4.2): in an Itô market the logarithm of
  the numéraire portfolio is `½ ∫ |λ|² dt + ∫ λ dW`.
* [J. Mancin and W. J. Runggaldier, *On the Existence of Martingale Measures in Jump Diffusion
  Market Models*][MancinRunggaldier2015], Proposition 3.11: the discounted growth-optimal
  portfolio is the inverse of a supermartingale deflator, because every benchmarked portfolio is
  a nonnegative local martingale.
* [J. M. Harrison and S. R. Pliska, *Martingales and Stochastic Integrals in the Theory of
  Continuous Trading*][HarrisonPliska1981]
* [H. Geman, N. El Karoui and J.-C. Rochet, *Changes of Numéraire, Changes of Probability Measure
  and Option Pricing*][GemanElKarouiRochet1995]

## Tags

numéraire portfolio, log-optimal portfolio, growth-optimal portfolio, market price of risk,
supermartingale deflator, Black–Scholes market, change of numéraire, MSC 91G10, MSC 60G44,
JEL G11
-/

@[expose] public section

noncomputable section

namespace MathFinLib.LogOptimalNumeraire

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-! ### The Black–Scholes market -/

/-- The bank account of the Black–Scholes market: one unit at time zero growing at the rate `r`,
`t ↦ e^{rt}`. -/
def bankAccount (r : ℝ) (t : ℝ≥0) : ℝ := Real.exp (r * (t : ℝ))

/-- The Black–Scholes stock along the physical Brownian motion `W`: `S₀ exp((m − σ²/2) t + σW_t)`,
the asset of drift `m` and volatility `σ` solved out of `dS = S(m dt + σ dW)`. On the physical
market this is the price path of `Contracts.BlackScholes.pathAssets S₀ m σ W`. -/
def bsStock (S₀ m σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  S₀ * Real.exp ((m - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω)

/-- The wealth of the log-optimal portfolio of the Black–Scholes market: the wealth of the Merton
fraction `(m - r) / (γ σ²)` at `γ = 1`, from the initial wealth `w` at time zero. By
`MertonPortfolio.isGreatest_integral_log` this fraction maximises expected log wealth among all
strategies. -/
def logOptimalWealth (r m σ w : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  MertonPortfolio.fractionWealth r m σ 0 w W (MertonPortfolio.mertonFraction r m σ 1) t ω

/-- The market price of risk `θ = (m - r) / σ`: the volatility-weighted excess return of the
Black–Scholes stock over the bank rate. -/
def marketPriceOfRisk (r m σ : ℝ) : ℝ := (m - r) / σ

variable {r m σ w S₀ : ℝ}

/-- The fraction `(m - r) / σ²` of the Merton family at `γ = 1`, in terms of the market price of
risk: its stock multiple is `θ` and its drift contribution `θ²`. -/
private theorem mertonFraction_mul (hσ : σ ≠ 0) :
    MertonPortfolio.mertonFraction r m σ 1 * σ = marketPriceOfRisk r m σ
      ∧ MertonPortfolio.mertonFraction r m σ 1 * (m - r) = (marketPriceOfRisk r m σ) ^ 2 := by
  constructor
  · simp only [MertonPortfolio.mertonFraction, marketPriceOfRisk]
    field_simp
  · simp only [MertonPortfolio.mertonFraction, marketPriceOfRisk]
    field_simp

omit mΩ in
/-- The log-optimal wealth has the explicit form `w exp((r + θ²/2) t + θ (W_t − W₀))` with the
market price of risk `θ`. -/
private theorem logOptimalWealth_eq (hσ : σ ≠ 0) (t : ℝ≥0) (ω : Ω) :
    logOptimalWealth r m σ w W t ω
      = w * Real.exp ((r + (marketPriceOfRisk r m σ) ^ 2 / 2) * (t : ℝ)
        + marketPriceOfRisk r m σ * (W t ω - W 0 ω)) := by
  have hσ2 : (MertonPortfolio.mertonFraction r m σ 1 * σ) ^ 2
      = (marketPriceOfRisk r m σ) ^ 2 := by
    rw [mertonFraction_mul hσ |>.1]
  simp only [logOptimalWealth, MertonPortfolio.fractionWealth, min_eq_right zero_le,
    tsub_zero, marketPriceOfRisk, MertonPortfolio.mertonFraction]
  congr 2
  field_simp
  ring

omit mΩ in
/-- The bank account deflated by the log-optimal wealth is `w⁻¹` times a Wald exponential before
the (almost surely zero) shift `W₀`. -/
private theorem bank_div_eq (hσ : σ ≠ 0) (hw : 0 < w) (t : ℝ≥0) (ω : Ω) :
    bankAccount r t / logOptimalWealth r m σ w W t ω
      = (1 / w) * Real.exp (-(marketPriceOfRisk r m σ) * (W t ω - W 0 ω)
        - (marketPriceOfRisk r m σ) ^ 2 * (t : ℝ) / 2) := by
  have hw0 : w ≠ 0 := ne_of_gt hw
  rw [logOptimalWealth_eq hσ t ω, bankAccount]
  field_simp [Real.exp_ne_zero]
  rw [← Real.exp_add]
  congr 1
  ring

omit mΩ in
/-- The market price of risk times the volatility is the excess return of the stock over the bank
rate. -/
private theorem marketPriceOfRisk_mul_sigma (hσ : σ ≠ 0) :
    marketPriceOfRisk r m σ * σ = m - r := by
  simp only [marketPriceOfRisk]
  field_simp

omit mΩ in
/-- The stock deflated by the log-optimal wealth is `(S₀/w)` times a Wald exponential of
volatility `σ − θ`, up to the (almost surely zero) factor `exp(σW₀)`: the excess drift `m − r`
of the stock cancels against the numéraire's. -/
private theorem stock_div_eq (hσ : σ ≠ 0) (hw : 0 < w) (t : ℝ≥0) (ω : Ω) :
    bsStock S₀ m σ W t ω / logOptimalWealth r m σ w W t ω
      = (S₀ / w) * Real.exp (-(σ - marketPriceOfRisk r m σ) ^ 2 * (t : ℝ) / 2
        + (σ - marketPriceOfRisk r m σ) * (W t ω - W 0 ω) + σ * W 0 ω) := by
  have hθs : marketPriceOfRisk r m σ * σ = m - r := marketPriceOfRisk_mul_sigma hσ
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hsplit : (S₀ * Real.exp ((m - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω))
      / (w * Real.exp ((r + (marketPriceOfRisk r m σ) ^ 2 / 2) * (t : ℝ)
        + marketPriceOfRisk r m σ * (W t ω - W 0 ω)))
      = (S₀ / w) * ((Real.exp ((m - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω))
        / Real.exp ((r + (marketPriceOfRisk r m σ) ^ 2 / 2) * (t : ℝ)
        + marketPriceOfRisk r m σ * (W t ω - W 0 ω))) := by
    field_simp [Real.exp_ne_zero]
  rw [logOptimalWealth_eq hσ t ω, bsStock, hsplit, ← Real.exp_sub]
  congr 2
  linear_combination hθs * -(t : ℝ)

/-- **The bank account deflated by the log-optimal wealth is a martingale** under the physical
measure. Quoted in units of the log-optimal portfolio the bank account has no drift: the quotient
is `w⁻¹` times the Wald exponential `exp(−θW − θ²t/2)` at the market price of risk
`θ = (m − r)/σ`. -/
theorem bankAccount_div_logOptimalWealth_isMartingale (hB : IsFilteredPreBrownian W ℱ μ)
    (hσ : σ ≠ 0) (hw : 0 < w) :
    Martingale (fun t ω ↦ bankAccount r t / logOptimalWealth r m σ w W t ω) ℱ μ := by
  have hzero := (IsBrownianFamily.singleton hB).ae_zero_eq_zero
  have hwald := (hB.waldExponential_isMartingale (-marketPriceOfRisk r m σ)).smul (1 / w)
  have hsq : (-marketPriceOfRisk r m σ) ^ 2 = marketPriceOfRisk r m σ ^ 2 := by ring
  have hfeq : ((1 / w) • (fun u ω ↦
      Real.exp (-marketPriceOfRisk r m σ * W u ω
        - (-marketPriceOfRisk r m σ) ^ 2 * (u : ℝ) / 2)))
      = fun t ω ↦ (1 / w) * Real.exp (-marketPriceOfRisk r m σ * W t ω
        - marketPriceOfRisk r m σ ^ 2 * (t : ℝ) / 2) := by
    funext t ω
    simp only [hsq, Pi.smul_apply, smul_eq_mul]
  rw [hfeq] at hwald
  have hgt (t : ℝ≥0) : (fun ω ↦ bankAccount r t / logOptimalWealth r m σ w W t ω)
      =ᵐ[μ] (fun ω ↦ (1 / w) * Real.exp (-marketPriceOfRisk r m σ * W t ω
        - marketPriceOfRisk r m σ ^ 2 * (t : ℝ) / 2)) := by
    filter_upwards [hzero] with ω hω
    have h0 : W 0 ω = 0 := hω ()
    rw [bank_div_eq hσ hw t ω, h0, sub_zero]
  have hsm (t : ℝ≥0) : StronglyMeasurable[ℱ t]
      (fun ω ↦ bankAccount r t / logOptimalWealth r m σ w W t ω) := by
    have hnum : logOptimalWealth r m σ w W t
        = fun ω ↦ w * Real.exp ((r + marketPriceOfRisk r m σ ^ 2 / 2) * (t : ℝ)
          + marketPriceOfRisk r m σ * (W t ω - W 0 ω)) := by
      funext ω
      rw [logOptimalWealth_eq hσ t ω]
    have hW : StronglyMeasurable[ℱ t] (fun ω ↦ W t ω) := hB.stronglyAdapted t
    have hW0 : StronglyMeasurable[ℱ t] (fun ω ↦ W 0 ω) :=
      (hB.stronglyAdapted 0).mono (ℱ.mono zero_le)
    have h1 : StronglyMeasurable[ℱ t] (fun ω ↦ (r + marketPriceOfRisk r m σ ^ 2 / 2) * (t : ℝ)
        + marketPriceOfRisk r m σ * (W t ω - W 0 ω)) :=
      stronglyMeasurable_const.add ((hW.sub hW0).const_mul (marketPriceOfRisk r m σ))
    rw [hnum]
    exact stronglyMeasurable_const.div
      ((Real.continuous_exp.comp_stronglyMeasurable h1).const_mul w)
  refine hwald.congr hsm (fun t ↦ (hgt t).symm)

/-- **The stock deflated by the log-optimal wealth is a martingale** under the physical measure.
The quotient is `(S₀/w)` times the Wald exponential `exp((σ − θ)W − (σ − θ)²t/2)`: the stock's
excess drift `m − r = θσ` cancels against the numéraire's drift, leaving the volatility
`σ − θ` and none of the stock drift. -/
theorem stock_div_logOptimalWealth_isMartingale (hB : IsFilteredPreBrownian W ℱ μ)
    (hσ : σ ≠ 0) (hw : 0 < w) :
    Martingale (fun t ω ↦ bsStock S₀ m σ W t ω / logOptimalWealth r m σ w W t ω) ℱ μ := by
  have hzero := (IsBrownianFamily.singleton hB).ae_zero_eq_zero
  have hwald := (hB.waldExponential_isMartingale
    (σ - marketPriceOfRisk r m σ)).smul (S₀ / w)
  have hfeq : ((S₀ / w) • (fun u ω ↦ Real.exp
      ((σ - marketPriceOfRisk r m σ) * W u ω
        - (σ - marketPriceOfRisk r m σ) ^ 2 * (u : ℝ) / 2)))
      = fun t ω ↦ (S₀ / w) * Real.exp ((σ - marketPriceOfRisk r m σ) * W t ω
        - (σ - marketPriceOfRisk r m σ) ^ 2 * (t : ℝ) / 2) := by
    funext t ω
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hfeq] at hwald
  have hgt (t : ℝ≥0) : (fun ω ↦ bsStock S₀ m σ W t ω / logOptimalWealth r m σ w W t ω)
      =ᵐ[μ] (fun ω ↦ (S₀ / w) * Real.exp ((σ - marketPriceOfRisk r m σ) * W t ω
        - (σ - marketPriceOfRisk r m σ) ^ 2 * (t : ℝ) / 2)) := by
    filter_upwards [hzero] with ω hω
    have h0 : W 0 ω = 0 := hω ()
    rw [stock_div_eq hσ hw t ω, h0, sub_zero, mul_zero, add_zero]
    congr 2
    ring
  have hsm (t : ℝ≥0) : StronglyMeasurable[ℱ t]
      (fun ω ↦ bsStock S₀ m σ W t ω / logOptimalWealth r m σ w W t ω) := by
    have hnum : logOptimalWealth r m σ w W t
        = fun ω ↦ w * Real.exp ((r + marketPriceOfRisk r m σ ^ 2 / 2) * (t : ℝ)
          + marketPriceOfRisk r m σ * (W t ω - W 0 ω)) := by
      funext ω
      rw [logOptimalWealth_eq hσ t ω]
    have hW : StronglyMeasurable[ℱ t] (fun ω ↦ W t ω) := hB.stronglyAdapted t
    have hW0 : StronglyMeasurable[ℱ t] (fun ω ↦ W 0 ω) :=
      (hB.stronglyAdapted 0).mono (ℱ.mono zero_le)
    have h1 : StronglyMeasurable[ℱ t] (fun ω ↦ (r + marketPriceOfRisk r m σ ^ 2 / 2) * (t : ℝ)
        + marketPriceOfRisk r m σ * (W t ω - W 0 ω)) :=
      stronglyMeasurable_const.add ((hW.sub hW0).const_mul (marketPriceOfRisk r m σ))
    have h2 : StronglyMeasurable[ℱ t] (fun ω ↦ (m - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω) :=
      stronglyMeasurable_const.add (hW.const_mul σ)
    rw [hnum]
    exact (stronglyMeasurable_const.mul
      (Real.continuous_exp.comp_stronglyMeasurable h2)).div
      ((Real.continuous_exp.comp_stronglyMeasurable h1).const_mul w)
  refine hwald.congr hsm (fun t ↦ (hgt t).symm)

/-! ### The differentials -/

/-- An exponential `c exp(a t + b W_t)` of a Brownian motion solves its linear equation:
`d(c exp(a t + b W)) = (a + b²/2) c exp(a t + b W) dt + b c exp(a t + b W) dW`, on the filtration
with the null sets added. -/
private theorem exp_linear_hasItoDifferential (hB : IsFilteredPreBrownian W ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ W t ω) (T : ℝ≥0) (c a b : ℝ) :
    HasItoDifferential ((IsBrownianFamily.singleton hB).nullAugmentation (μ := μ)) T
      (fun t ω ↦ c * Real.exp (a * (t : ℝ) + b * W t ω))
      (fun s ω ↦ (a + b ^ 2 / 2) * (c * Real.exp (a * (s : ℝ) + b * W s ω)))
      (fun _ s ω ↦ b * (c * Real.exp (a * (s : ℝ) + b * W s ω))) := by
  have hFam := (IsBrownianFamily.singleton hB).nullAugmentation (μ := μ)
  have hWcFam : ∀ (_ : Unit) ω, Continuous fun t ↦ W t ω := fun _ ↦ hBc
  have hdW : HasItoDifferential hFam T ((fun _ : Unit => W) default) (fun _ _ ↦ 0)
    (fun _ _ _ ↦ 1) :=
    HasItoDifferential.single_brownian hFam hWcFam T
  have hf_t (t x : ℝ) : HasDerivAt (fun s ↦ c * Real.exp (a * s + b * x))
      (c * (Real.exp (a * t + b * x) * a)) t := by
    have h := ((((hasDerivAt_id' t).const_mul a).add
      (hasDerivAt_const (x := t) (b * x))).exp).const_mul c
    simpa using h
  have hf_x (t x : ℝ) : HasDerivAt (fun u ↦ c * Real.exp (a * t + b * u))
      (c * (b * Real.exp (a * t + b * x))) x := by
    refine ((((hasDerivAt_const (x := x) (a * t)).add
      ((hasDerivAt_id' x).const_mul b)).exp).const_mul c).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hf_xx (t x : ℝ) : HasDerivAt (fun u ↦ c * (b * Real.exp (a * t + b * u)))
      (c * (b * (Real.exp (a * t + b * x) * b))) x := by
    refine ((((hasDerivAt_const (x := x) (a * t)).add
      ((hasDerivAt_id' x).const_mul b)).exp).const_mul b).const_mul c |>.congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  refine (HasItoDifferential.comp_time hWcFam le_sup_right hdW hf_t hf_x hf_xx
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).congr
    (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by
      simp only [mul_zero, mul_one, Fintype.sum_unique]
      ring)
    fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by ring

/-- **The log-optimal wealth solves its equation.** On the filtration with the null sets added,
`dN = N((r + θ²) dt + θ dW)` with the market price of risk `θ = (m − r)/σ`: the wealth grows at
the bank rate plus half the squared market price of risk, at volatility `θ` — the
growth-optimal differential of Kardaras–Platen's equation (4.2) with the bank growth added. -/
theorem logOptimalWealth_hasItoDifferential (hB : IsFilteredPreBrownian W ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) (T : ℝ≥0) :
    HasItoDifferential ((IsBrownianFamily.singleton hB).nullAugmentation (μ := μ)) T
      (logOptimalWealth r m σ w W)
      (fun s ω ↦ logOptimalWealth r m σ w W s ω * (r + marketPriceOfRisk r m σ ^ 2))
      (fun _ s ω ↦ logOptimalWealth r m σ w W s ω * marketPriceOfRisk r m σ) := by
  have hzero := (IsBrownianFamily.singleton hB).ae_zero_eq_zero
  have h := exp_linear_hasItoDifferential hB hBc T w
    (r + marketPriceOfRisk r m σ ^ 2 / 2) (marketPriceOfRisk r m σ)
  have hproc : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      w * Real.exp ((r + marketPriceOfRisk r m σ ^ 2 / 2) * (t : ℝ)
        + marketPriceOfRisk r m σ * W t ω) = logOptimalWealth r m σ w W t ω := by
    filter_upwards [hzero] with ω hω t _
    rw [logOptimalWealth_eq hσ t ω, hω (), sub_zero]
  refine h.congr hproc
    (by
      filter_upwards [hzero] with ω hω
      exact ae_of_all _ fun s ↦ by
        rw [logOptimalWealth_eq hσ s ω, hω (), sub_zero]
        ring)
    fun _ ↦ by
      filter_upwards [hzero] with ω hω
      exact ae_of_all _ fun s ↦ by
        rw [logOptimalWealth_eq hσ s ω, hω (), sub_zero]
        ring

/-- **The Black–Scholes stock solves its fraction-form equation.** On the filtration with the
null sets added, `dS = S(m dt + σ dW)` — the hypothesis form of the Itô market below, at the
constant drift `m` and volatility `σ`. -/
theorem bsStock_hasItoDifferential (hB : IsFilteredPreBrownian W ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ W t ω) (T : ℝ≥0) :
    HasItoDifferential ((IsBrownianFamily.singleton hB).nullAugmentation (μ := μ)) T
      (bsStock S₀ m σ W)
      (fun s ω ↦ bsStock S₀ m σ W s ω * m)
      (fun _ s ω ↦ bsStock S₀ m σ W s ω * σ) := by
  have h := exp_linear_hasItoDifferential hB hBc T S₀ (m - σ ^ 2 / 2) σ
  refine h.congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp only [bsStock]; ring)
    fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp only [bsStock]; ring

/-- **The numéraire measure of the log-optimal wealth is the physical measure.** Let `Q = Z μ` be
the Girsanov measure of the constant market price of risk `θ`, `Z = exp(−θW_T − θ²T/2)` — the
bank-account pricing measure. The change of numéraire from the bank account to the log-optimal
wealth `N` has density `N_T/(w e^{rT}) = exp(θW_T + θ²T/2) = Z⁻¹`, and `Z⁻¹ · Z = 1`: the
numéraire measure `numeraireMeasure Q (e^{rT}) N_T 1 w` equals `μ`. With the Girsanov
martingale measure, the traded prices are martingales in the bank unit under `Q` and in units of
`N` under `μ`. -/
theorem numeraireMeasure_logOptimalWealth_eq (hB : IsFilteredPreBrownian W ℱ μ)
    (hσ : σ ≠ 0) (hw : 0 < w) (T : ℝ≥0) :
    numeraireMeasure
      (μ.withDensity fun ω ↦ ENNReal.ofReal
        (ZTpred hB T (isStronglyPredictable_const (marketPriceOfRisk r m σ))
          (fun _ _ ↦ le_rfl) ω))
      (fun _ ↦ bankAccount r T) (logOptimalWealth r m σ w W T) 1 w = μ := by
  have hzero := (IsBrownianFamily.singleton hB).ae_zero_eq_zero
  have hw0 : w ≠ 0 := ne_of_gt hw
  set θ := marketPriceOfRisk r m σ with hθ
  set f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (ZTpred hB T (isStronglyPredictable_const θ) (fun _ _ ↦ le_rfl) ω) with hf
  set g : Ω → ℝ≥0∞ :=
    numeraireDensity (fun _ ↦ bankAccount r T) (logOptimalWealth r m σ w W T) 1 w
    with hgdef
  have hfexp : f =ᵐ[μ] fun ω ↦ ENNReal.ofReal
      (Real.exp (-θ * W T ω - θ ^ 2 * (T : ℝ) / 2)) :=
    (ZTpred_const_ae_eq hB θ T).fun_comp ENNReal.ofReal
  rw [numeraireMeasure, ← hgdef, withDensity_congr_ae hfexp]
  refine Measure.ext fun A hA ↦ ?_
  have hfme : Measurable fun ω ↦ ENNReal.ofReal
      (Real.exp (-θ * W T ω - θ ^ 2 * (T : ℝ) / 2)) := by
    refine Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp ?_)
    exact (((measurable_const.mul
      (((hB.stronglyAdapted T).mono (ℱ.le T)).measurable)).sub
      (measurable_const)))
  have hgme : Measurable g := by
    have hbody : g = fun u : Ω ↦ ENNReal.ofReal
        (logOptimalWealth r m σ w W T u * 1 / (w * bankAccount r T)) := rfl
    rw [hbody]
    have hW : Measurable fun ω ↦ W T ω := ((hB.stronglyAdapted T).mono (ℱ.le T)).measurable
    have hW0 : Measurable fun ω ↦ W 0 ω := ((hB.stronglyAdapted 0).mono (ℱ.le 0)).measurable
    have hN : Measurable fun ω ↦ w * Real.exp ((r + θ ^ 2 / 2) * (T : ℝ)
        + θ * (W T ω - W 0 ω)) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.add ((hW.sub hW0).const_mul θ))).const_mul w
    rw [funext (logOptimalWealth_eq hσ T)]
    simp only [mul_one]
    exact Measurable.ennreal_ofReal
      (hN.div (measurable_const.mul measurable_const))
  have hprod : (fun ω ↦ ENNReal.ofReal (Real.exp (-θ * W T ω - θ ^ 2 * (T : ℝ) / 2))
      * g ω) =ᵐ[μ] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [hzero] with ω hω
    have hrat : w * Real.exp ((r + θ ^ 2 / 2) * (T : ℝ) + θ * W T ω)
        / (w * Real.exp (r * (T : ℝ))) = Real.exp (θ ^ 2 * (T : ℝ) / 2 + θ * W T ω) := by
      have hcore : w * Real.exp ((r + θ ^ 2 / 2) * (T : ℝ) + θ * W T ω)
          * (w * Real.exp (r * (T : ℝ)))⁻¹
          = Real.exp (θ ^ 2 * (T : ℝ) / 2 + θ * W T ω) := by
        field_simp [Real.exp_ne_zero]
        rw [← Real.exp_add]
        congr 2
        ring
      rwa [div_eq_mul_inv]
    have hbody : g = fun u : Ω ↦ ENNReal.ofReal
        (logOptimalWealth r m σ w W T u * 1 / (w * bankAccount r T)) := rfl
    rw [hbody, funext (logOptimalWealth_eq hσ T), ← hθ]
    simp only [mul_one]
    rw [hω (), sub_zero, bankAccount, hrat, ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
      ← Real.exp_add]
    rw [show (-θ * W T ω - θ ^ 2 * (T : ℝ) / 2)
        + (θ ^ 2 * (T : ℝ) / 2 + θ * W T ω) = 0 by ring]
    simp
  have hprodind : (fun ω ↦ ENNReal.ofReal (Real.exp (-θ * W T ω - θ ^ 2 * (T : ℝ) / 2))
      * Set.indicator A g ω) =ᵐ[μ] fun ω ↦ Set.indicator A (1 : Ω → ℝ≥0∞) ω := by
    filter_upwards [hprod] with ω hprodω
    by_cases hωA : ω ∈ A
    · simpa [Set.indicator_of_mem hωA] using hprodω
    · simp [Set.indicator_of_notMem hωA]
  rw [withDensity_apply g hA, ← lintegral_indicator hA,
    lintegral_withDensity_eq_lintegral_mul _ hfme (hgme.indicator hA)]
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae hprodind, lintegral_indicator_one hA]

end MathFinLib.LogOptimalNumeraire

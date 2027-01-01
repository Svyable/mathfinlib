/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.BlackScholes.BlackScholesSDE
public import MathFinLib.Models.BlackScholes.BlackScholesContractHedge

/-!
# The Black–Scholes price under a random physical drift

The physical drift of the stock is a bounded predictable process `m` instead of a constant:
`dS = m S dt + σ S dW`, with a constant volatility `σ ≠ 0` and a constant rate `r`. The stock
`S_t = S₀ exp(∫₀ᵗ m ds − σ²t/2 + σ W_t)` solves this equation when the paths of `W` are
continuous (`driftAssets`). The filtration `𝓕` is any one for which `W` is a Brownian motion, so the
drift may depend on information other than the path of `W`.

The market price of risk `θ_t = (m_t − r)/σ` is bounded and predictable. Under the measure `Q` with
the Girsanov density of `θ` at a horizon `H`, the process `B^θ_t = W_t + ∫₀^{t∧H} θ ds` is a
Brownian motion for `𝓕`, and on `[0, H]` the stock is the risk-neutral stock
`S₀ exp((r − σ²/2)t + σ B^θ_t)`. So `Q` is a pricing measure of the market, and the price under `Q`
of a contract that reads the stock at fixed dates in `[0, H]` does not depend on the drift: it is
the price in the Black–Scholes market with any constant drift.

`discounted_isEMM_of_novikov` proves that the process `S₀ exp(σ B^θ_t − σ²t/2)` is a martingale
under the Girsanov measure of any predictable `θ` that satisfies Novikov's condition. This module
treats a bounded `θ` and prices contracts in a `Market`. The pricing measure is not read off that
theorem: the law of `B^θ` under `Q` is needed for the prices, and it gives the martingale as well
(`isPricingMeasure_of_isFilteredPreBrownian`, which also serves the constant drift).

The filtration can be larger than the one `B^θ` generates, and then the market can have other
pricing measures. The prices below are the prices under `Q`; uniqueness of the pricing measure is
not claimed.

## Main definitions

* `BlackScholes.driftMarket`: the market of the stock with drift `m` and the bank account `e^{rt}`.
* `BlackScholes.driftGirsanovMeasure`: the Girsanov measure of `θ = (m − r)/σ` at the horizon `H`.

## Main results

* `BlackScholes.hasItoDifferential_driftAssets`: the asset solves `dS = m S dt + σ S dW`, for
  continuous paths of `W` and the filtration `𝓕` with the null sets added.
* `BlackScholes.driftMarket_const`, `BlackScholes.driftGirsanovMeasure_const`: with a constant drift
  and the filtration of `W` these are `market` and `constGirsanovMeasure`.
* `BlackScholes.isMoneyMarket_driftMarket`: the numéraire is the bank account `e^{rt}`.
* `BlackScholes.isStronglyPredictable_priceOfRisk`, `BlackScholes.abs_priceOfRisk_le`: `θ` is
  predictable, and `|θ| ≤ (C + |r|)/|σ|` if `|m| ≤ C`.
* `BlackScholes.isFilteredPreBrownian_driftDriver`: `B^θ` is a Brownian motion for `𝓕` under `Q`.
* `BlackScholes.isEquivProbMeasure_driftGirsanovMeasure`: `Q` is equivalent to the physical measure.
* `BlackScholes.isPricingMeasure_driftGirsanovMeasure`: for `σ ≠ 0`, `Q` is a pricing measure of
  the market at every horizon `T ≤ H`.
* `BlackScholes.price_driftMarket_eq_market`: for `σ ≠ 0`, a fixed-dated contract observed in
  `[0, H]` has the price it has in the Black–Scholes market with any constant drift.
* `BlackScholes.price_terminalClaim_driftMarket`: for `σ ≠ 0`, a claim `g(S_T)` with `T ≤ H` is
  worth `e^{−rT} ∫ g(S₀ exp((r − σ²/2)T + σx)) dN(0, T)(x)`.
* `BlackScholes.price_europeanCall_driftMarket`, `BlackScholes.price_europeanPut_driftMarket`: for
  `σ ≠ 0` and `0 < T ≤ H` the call and the put have their Black–Scholes values.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.2.1,
  Theorem 5.2.3
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], 3.5
* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]

## Tags

Black–Scholes market, random drift, market price of risk, Girsanov theorem, pricing measure,
risk-neutral valuation, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathFinLib ItoIntegralL2 AdaptedDrift
open MathFinLib.FilteredIto (IsBrownianFamily)
open scoped NNReal ENNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {m : ℝ≥0 → Ω → ℝ} {C : ℝ}

/-- **The Black–Scholes market with a random drift**: the information `𝓕`, the asset
`S₀ exp(∫₀ᵗ m ds − σ²t/2 + σ W_t)` for a predictable physical drift `m`, and the bank account
`e^{rt}` as numéraire. The asset has its meaning where the paths of `m` are integrable
(`driftAssets`); the pricing results below assume that `m` is bounded. -/
noncomputable def driftMarket (μ : Measure Ω) (hW : StronglyAdapted 𝓕 W)
    (hm : IsStronglyPredictable 𝓕 m) (S_0 r σ : ℝ) : Market Unit Ω where
  P := μ
  𝓕 := 𝓕
  asset := driftAssets S_0 m σ W
  numeraire t _ := Real.exp (r * t)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted _ t := ((((stronglyAdapted_driftPath_of_isStronglyPredictable hm t).measurable.sub
    measurable_const).add ((hW t).measurable.const_mul σ)).exp.const_mul S_0).stronglyMeasurable
  numeraire_adapted _ := stronglyMeasurable_const

/-- The numéraire of the market with a random drift is the bank account `e^{rt}`. -/
theorem isMoneyMarket_driftMarket (hW : StronglyAdapted 𝓕 W) (hm : IsStronglyPredictable 𝓕 m)
    (S_0 r σ : ℝ) : (driftMarket μ hW hm S_0 r σ).IsMoneyMarket r :=
  ⟨fun _ _ ↦ rfl⟩

/-- With a constant drift and the filtration of `W` the market is the Black–Scholes market. -/
theorem driftMarket_const (hWmeas : ∀ t, Measurable (W t)) (S_0 b r σ : ℝ) :
    driftMarket μ (stronglyAdapted_natFiltration hWmeas) (isStronglyPredictable_const b) S_0 r σ
      = market μ hWmeas S_0 b r σ := by
  simp only [driftMarket, market, driftAssets_const]

/-- Each path of a bounded predictable drift is integrable on a bounded time interval. -/
private lemma integrableOn_drift (hm : IsStronglyPredictable 𝓕 m) (hC : ∀ t ω, |m t ω| ≤ C)
    (T : ℝ≥0) (ω : Ω) : IntegrableOn (fun s ↦ m s ω) (Set.Ioc 0 T) timeMeasure :=
  Measure.integrableOn_of_bounded (by simp [timeMeasure_Ioc])
    (FilteredIto.IsStronglyPredictable.measurable_path hm ω).aestronglyMeasurable
    (ae_of_all _ fun s ↦ hC s ω)

/-- The market price of risk of a predictable drift is predictable. -/
lemma isStronglyPredictable_priceOfRisk (hm : IsStronglyPredictable 𝓕 m) (r σ : ℝ) :
    IsStronglyPredictable 𝓕 fun t ω ↦ (m t ω - r) / σ :=
  (hm.measurable.sub_const r |>.div_const σ).stronglyMeasurable

omit mΩ in
/-- The market price of risk of a drift bounded by `C` is bounded by `(C + |r|)/|σ|`. -/
lemma abs_priceOfRisk_le (hC : ∀ t ω, |m t ω| ≤ C) (r σ : ℝ) (t : ℝ≥0) (ω : Ω) :
    |(m t ω - r) / σ| ≤ (C + |r|) / |σ| := by
  rw [abs_div]
  gcongr
  exact (abs_sub _ _).trans (add_le_add_left (hC t ω) _)

variable [IsProbabilityMeasure μ]

/-- **The asset solves its equation**: `dS = m S dt + σ S dW` on every horizon `T`, when every
path of `W` is continuous, for the filtration `𝓕` with the null sets of `μ` added. -/
theorem hasItoDifferential_driftAssets (hW : IsFilteredPreBrownian W 𝓕 μ)
    (hWcont : ∀ ω, Continuous fun t ↦ W t ω) (hm : IsStronglyPredictable 𝓕 m)
    (hC : ∀ t ω, |m t ω| ≤ C) (T : ℝ≥0) (S_0 σ : ℝ) :
    HasItoDifferential (IsBrownianFamily.singleton hW).nullAugmentation T
      (driftAssets S_0 m σ W ()) (fun s ω ↦ m s ω * driftAssets S_0 m σ W () s ω)
      fun _ s ω ↦ σ * driftAssets S_0 m σ W () s ω := by
  have h1 : HasItoDifferential (.singleton hW) T (driftPath m) m fun (_ : Unit) _ _ ↦ 0 :=
    .of_driftPath _ (fun _ ↦ hWcont) (x := fun _ ↦ 0) measurable_const
      (.of_norm_le hm (g := fun _ _ ↦ C) (fun _ ↦ continuousOn_const) fun ω s _ ↦ hC s ω)
      (ae_of_all _ fun _ _ _ ↦ (zero_add _).symm)
  have h2 := HasItoDifferential.drift_add_brownian (.singleton hW) (fun _ ↦ hWcont) T
    (-(σ ^ 2 / 2)) fun _ : Unit ↦ σ
  refine ((((h1.add h2 fun _ ↦ hWcont).nullAugmentation fun _ ↦ hWcont).rexp (fun _ ↦ hWcont)
    le_sup_right).const_mul (fun _ ↦ hWcont) S_0).congr (ae_of_all _ fun ω t _ ↦ ?_)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · simp only [driftAssets, Fintype.sum_unique]
    congr 2
    ring
  · simp only [driftAssets, Fintype.sum_unique]
    ring_nf
  · simp only [driftAssets, Fintype.sum_unique]
    ring_nf

/-- **The Girsanov measure of a random drift** at the horizon `H`: the measure with density
`exp(−∫₀ᴴ θ dW − ½∫₀ᴴ θ² ds)` for the market price of risk `θ = (m − r)/σ` of a drift `m` bounded
by `C`. For `σ = 0` there is no market price of risk: the quotient is then the junk value `0`. -/
noncomputable def driftGirsanovMeasure (hW : IsFilteredPreBrownian W 𝓕 μ)
    (hm : IsStronglyPredictable 𝓕 m) (hC : ∀ t ω, |m t ω| ≤ C) (r σ : ℝ) (H : ℝ≥0) : Measure Ω :=
  μ.withDensity fun ω ↦ ENNReal.ofReal
    (ZTpred hW H (isStronglyPredictable_priceOfRisk hm r σ) (abs_priceOfRisk_le hC r σ) ω)

/-- With a constant drift and the filtration of `W` the measure is `constGirsanovMeasure`. -/
theorem driftGirsanovMeasure_const (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (b r σ : ℝ) (H : ℝ≥0) :
    driftGirsanovMeasure (hW.isFilteredPreBrownian hWmeas) (isStronglyPredictable_const b)
        (fun _ _ ↦ le_rfl) r σ H
      = constGirsanovMeasure hW hWmeas ((b - r) / σ) H := rfl

section Pricing

variable (hW : IsFilteredPreBrownian W 𝓕 μ) (hm : IsStronglyPredictable 𝓕 m)
  (hC : ∀ t ω, |m t ω| ≤ C)

/-- **The driver of the random drift is a Brownian motion under `Q`**: `W_t + ∫₀^{t∧H} θ ds` for
`θ = (m − r)/σ`, for the filtration `𝓕` (`Btheta_isFilteredPreBrownian_predictable_of_bdd`). -/
theorem isFilteredPreBrownian_driftDriver (r σ : ℝ) (H : ℝ≥0) :
    IsFilteredPreBrownian (BthetaPred W (fun s ω ↦ (m s ω - r) / σ) H) 𝓕
      (driftGirsanovMeasure hW hm hC r σ H) :=
  Btheta_isFilteredPreBrownian_predictable_of_bdd hW _ _ H

/-- **The Girsanov measure of a random drift is equivalent to the physical measure.** -/
theorem isEquivProbMeasure_driftGirsanovMeasure (r σ : ℝ) (H : ℝ≥0) :
    IsEquivProbMeasure μ (driftGirsanovMeasure hW hm hC r σ H) := by
  obtain ⟨V, hV⟩ := exists_approxSeq (μ := μ) H (isStronglyPredictable_priceOfRisk hm r σ)
    (abs_priceOfRisk_le hC r σ)
  exact isEquivProbMeasure_withDensity_of_isProbabilityMeasure μ
    (memLp_ZTpred_one hW H _ _ V hV).aestronglyMeasurable.aemeasurable
    (.of_forall fun _ ↦ contDoleansExp_pos _ _ _ _)
    (isProbabilityMeasure_predGirsanov hW H _ _ V hV)

/-- **The Girsanov measure of a random drift is a pricing measure.** For `σ ≠ 0` and a bounded
predictable drift `m`, the Girsanov measure `Q` of `θ = (m − r)/σ` at a horizon `H` prices the
market at every horizon `T ≤ H`: it is equivalent to `μ`, and up to `H` the deflated asset is
`S₀ exp(σ B^θ_t − σ²t/2)`, a martingale since `B^θ` is a Brownian motion for `𝓕` under `Q`. The
constant drift is `isPricingMeasure_constGirsanovMeasure`. -/
theorem isPricingMeasure_driftGirsanovMeasure {S_0 r σ : ℝ} (hσ : σ ≠ 0) {T H : ℝ≥0}
    (hTH : T ≤ H) :
    (driftMarket μ hW.stronglyAdapted hm S_0 r σ).IsPricingMeasure T
      (driftGirsanovMeasure hW hm hC r σ H) :=
  isPricingMeasure_of_isFilteredPreBrownian (isEquivProbMeasure_driftGirsanovMeasure hW hm hC r σ H)
    (isFilteredPreBrownian_driftDriver hW hm hC r σ H)
    (isMoneyMarket_driftMarket hW.stronglyAdapted hm S_0 r σ) fun _ ht ω ↦
    driftAssets_eq_pathAssets hσ (ht.trans hTH) (integrableOn_drift hm hC _ ω)

/-- The Black–Scholes asset of a measurable driver is measurable at each date. -/
private lemma measurable_pathAssets {B : ℝ≥0 → Ω → ℝ} (hB : ∀ t, Measurable (B t)) (S_0 r σ : ℝ)
    (i : Unit) (t : ℝ≥0) : Measurable (pathAssets S_0 r σ B i t) :=
  (measurable_pathAssets_natFiltration hB S_0 r σ i t).mono ((natFiltration hB).le t) le_rfl

/-- The driver of any Black–Scholes asset enters a contract value through its law only: two
Brownian motions, on two spaces, give a fixed-dated contract the same value on `pathAssets`. -/
private lemma value_pathAssets_eq_of_isPreBrownianReal {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {Q : Measure Ω} {Q' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
    (hB : IsPreBrownianReal B Q) (hBm : ∀ t, Measurable (B t))
    (hB' : IsPreBrownianReal B' Q') (hBm' : ∀ t, Measurable (B' t)) (S_0 r σ : ℝ)
    {D : ℝ≥0 → ℝ} (c : Contract Unit) (hc : c.FixedDated) :
    c.value Q (fun t _ ↦ D t) (pathAssets S_0 r σ B)
      = c.value Q' (fun t _ ↦ D t) (pathAssets S_0 r σ B') := by
  have hobs := c.measurable_observation (D := fun t (_ : ℝ≥0 → ℝ) ↦ D t)
    (fun _ ↦ measurable_const)
      (measurable_pathAssets (B := fun t (x : ℝ≥0 → ℝ) ↦ x t) measurable_pi_apply S_0 r σ)
  refine c.value_eq_of_map_observation_eq hc (fun _ ↦ measurable_const)
    (measurable_pathAssets hBm S_0 r σ)
    (fun _ ↦ measurable_const) (measurable_pathAssets hBm' S_0 r σ) ?_
  have h := (hB.hasLaw_gaussianLimit (Measurable.of_eval hBm).aemeasurable).map_eq.trans
    (hB'.hasLaw_gaussianLimit (Measurable.of_eval hBm').aemeasurable).map_eq.symm
  exact (Measure.map_map hobs (Measurable.of_eval hBm)).symm.trans <|
    (congrArg (Measure.map _) h).trans (Measure.map_map hobs (Measurable.of_eval hBm'))

/-- **The price does not depend on the drift.** For `σ ≠ 0`, a bounded predictable drift `m` and a
fixed-dated contract `c` whose observation dates lie in `[0, H]`, the price of `c` in the market
with drift `m`, under its Girsanov measure, is the price of `c` in the Black–Scholes market with any
constant drift `b`, under the Girsanov measure of that market. Both are prices when the discounted
payoff is integrable. -/
theorem price_driftMarket_eq_market {S_0 r σ : ℝ} (hσ : σ ≠ 0) (b : ℝ) (H : ℝ≥0)
    (hWmeas : ∀ t, Measurable (W t)) (c : Contract Unit) (hc : c.FixedDated)
    (hH : ∀ p ∈ c.obsList, p.2 ≤ H) :
    (driftMarket μ hW.stronglyAdapted hm S_0 r σ).price (driftGirsanovMeasure hW hm hC r σ H) c
      = (market μ hWmeas S_0 b r σ).price
          (constGirsanovMeasure hW.toIsPreBrownianReal hWmeas ((b - r) / σ) H) c := by
  have hB := isFilteredPreBrownian_driftDriver hW hm hC r σ H
  rw [price_market, value_physical_eq_riskNeutral hW.toIsPreBrownianReal hWmeas hσ H c hc hH,
    ← value_pathAssets_eq_of_isPreBrownianReal hB.toIsPreBrownianReal
      (fun t ↦ ((hB.stronglyAdapted t).mono (𝓕.le t)).measurable)
      (isPreBrownianReal_girsanovDriver hW.toIsPreBrownianReal hWmeas ((b - r) / σ) H)
      (measurable_girsanovDriver hWmeas _ H) S_0 r σ c hc,
    ← value_driftAssets_eq_riskNeutral hσ H (ae_of_all _ fun ω ↦ integrableOn_drift hm hC H ω)
      c hc hH, Market.price_contract]
  exact congrArg (fun D ↦ c.value _ D _) (funext₂ (Market.deflator_of_numeraire_exp
    (isMoneyMarket_driftMarket hW.stronglyAdapted hm S_0 r σ)))

/-- **A claim on the terminal stock has its Black–Scholes price.** For `σ ≠ 0`, a bounded
predictable drift and a claim `c` that pays `g(S_T)` at its maturity `T ≤ H`, the price under the
Girsanov measure is `e^{−rT} ∫ g(S₀ exp((r − σ²/2)T + σx)) dN(0, T)(x)`. The drift does not appear.
As for every `Market.price`, it is a price when the discounted payoff is integrable. -/
theorem price_terminalClaim_driftMarket {S_0 r σ : ℝ} (hσ : σ ≠ 0) (c : TerminalClaim Unit)
    {H : ℝ≥0} (hH : c.maturity ≤ H) :
    (driftMarket μ hW.stronglyAdapted hm S_0 r σ).price (driftGirsanovMeasure hW hm hC r σ H) c
      = Real.exp (-r * c.maturity) *
          ∫ x, c.payoff (fun _ ↦ gbmValue S_0 r σ c.maturity x) ∂gaussianReal 0 c.maturity := by
  have hB := (isFilteredPreBrownian_driftDriver hW hm hC r σ H).toIsPreBrownianReal.hasLaw_eval
    c.maturity
  have hg : Measurable fun x ↦ c.payoff fun _ : Unit ↦ gbmValue S_0 r σ c.maturity x :=
    c.measurable.comp (.of_eval fun _ ↦ by simp only [gbmValue]; fun_prop)
  rw [Market.price_terminalClaim, ← integral_const_mul,
    ← hB.integral_comp (hg.const_mul _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Function.comp_apply, Market.deflator_of_numeraire_exp
    (isMoneyMarket_driftMarket hW.stronglyAdapted hm S_0 r σ)]
  congr 2
  funext _
  exact (driftAssets_eq_pathAssets hσ hH (integrableOn_drift hm hC _ ω)).trans
    (pathAssets_eq_gbmValue ..)

/-- **The call under a random drift has the Black–Scholes value**, for `σ ≠ 0` and a maturity
`0 < T ≤ H`. -/
theorem price_europeanCall_driftMarket {S_0 K r σ : ℝ} (hσ : σ ≠ 0) {T H : ℝ≥0} (hTH : T ≤ H)
    (hT : 0 < (T : ℝ)) :
    (driftMarket μ hW.stronglyAdapted hm S_0 r σ).price (driftGirsanovMeasure hW hm hC r σ H)
        (europeanCall K T) = bsCallPrice K r σ S_0 T := by
  have hWmeas (t : ℝ≥0) : Measurable (W t) := ((hW.stronglyAdapted t).mono (𝓕.le t)).measurable
  rw [price_driftMarket_eq_market hW hm hC hσ 0 H hWmeas _ (by simp [europeanCall,
    Contract.FixedDated]) (by simp [obsList_europeanCall, hTH])]
  exact price_europeanCall_eq_bsCallPrice hW.toIsPreBrownianReal hWmeas hTH hσ hT

/-- **The put under a random drift has the Black–Scholes value**, for `σ ≠ 0` and a maturity
`0 < T ≤ H`. -/
theorem price_europeanPut_driftMarket {S_0 K r σ : ℝ} (hσ : σ ≠ 0) {T H : ℝ≥0} (hTH : T ≤ H)
    (hT : 0 < (T : ℝ)) :
    (driftMarket μ hW.stronglyAdapted hm S_0 r σ).price (driftGirsanovMeasure hW hm hC r σ H)
        (europeanPut K T) = bsPutPrice K r σ S_0 T := by
  have hWmeas (t : ℝ≥0) : Measurable (W t) := ((hW.stronglyAdapted t).mono (𝓕.le t)).measurable
  rw [price_driftMarket_eq_market hW hm hC hσ 0 H hWmeas _ (by simp [europeanPut,
    Contract.FixedDated]) (by simp [europeanPut, europeanPutPayoff, Contract.obsList,
      Payoff.obsList, hTH])]
  exact price_europeanPut_eq_bsPutPrice hW.toIsPreBrownianReal hWmeas hTH hσ hT

end Pricing

end MathFinLib.Contracts.BlackScholes

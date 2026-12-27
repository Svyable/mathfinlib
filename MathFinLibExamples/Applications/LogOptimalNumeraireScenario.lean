/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# Constant holdings deflated by the log-optimal wealth

The worked use of the numéraire property (`MathFinLib.wealth_div_exists_isSupermartingale`):
in the Black–Scholes market, constant long holdings `φ₀` in the stock and `ψ₀` in the bank
account form a self-financing portfolio, and deflated by the wealth `N` of the log-optimal
Merton fraction the stopped deflated value less its initial value agrees, at every time and
almost surely, with a continuous local martingale from zero that is a supermartingale. No
admissible wealth of this shape outgrows the log-optimal portfolio in conditional expectation.

## Main results

* `MathFinLibExamples.LogOptimalNumeraireScenario.constantHoldings_deflated_isSupermartingale`

## References

* [J. B. Long, *The numeraire portfolio*][Long1990]
* [C. Kardaras, E. Platen, *Minimizing the expected market time to reach a certain wealth
  level*][KardarasPlaten2009]

## Tags

log-optimal portfolio, numeraire, change of numeraire, benchmark approach, MSC 91G80
-/

@[expose] public section

open MathFinLib MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto
open MathFinLib.LogOptimalNumeraire (bsStock bankAccount logOptimalWealth marketPriceOfRisk
  wealthProcess wealth_div_exists_isSupermartingale bankAccount_hasItoDifferential
  bsStock_hasItoDifferential logOptimalWealth_hasItoDifferential logOptimalWealth_eq)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal ENNReal

namespace MathFinLibExamples.LogOptimalNumeraireScenario

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {r m σ w S₀ φ₀ ψ₀ : ℝ} {T : ℝ≥0}

/-- **Constant holdings deflated by the log-optimal wealth are a supermartingale.** In the
Black–Scholes market with `0 < S₀`, `σ ≠ 0`, `0 < w` and continuous Brownian paths, put
`φ₀ ≥ 0` into the stock and `ψ₀ ≥ 0` into the bank account and never trade. Deflated by the
wealth `N` of the log-optimal Merton fraction `(m − r)/σ²`, the stopped value less its initial
value agrees with a continuous local martingale from zero that is a supermartingale. The
market-price-of-risk hypothesis of the general theorem is `σ · θ = m − r`, the definition of
`θ`; the numeraire dynamics and positivity are `logOptimalWealth_hasItoDifferential` and the
closed form `logOptimalWealth_eq`. -/
theorem constantHoldings_deflated_isSupermartingale (hB : IsFilteredPreBrownian W ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) (hw : 0 < w) (hS₀ : 0 < S₀)
    (hφ₀ : 0 ≤ φ₀) (hψ₀ : 0 ≤ ψ₀) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale M (ItoLocalMartingale.nullAugmentation ℱ μ) μ ∧
      Supermartingale M (ItoLocalMartingale.nullAugmentation ℱ μ) μ ∧
      StronglyAdapted (ItoLocalMartingale.nullAugmentation ℱ μ) M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t, (φ₀ * bsStock S₀ m σ W (min t T) ω + ψ₀ * bankAccount r (min t T))
          / logOptimalWealth r m σ w W (min t T) ω
        = (φ₀ * bsStock S₀ m σ W 0 ω + ψ₀ * bankAccount r 0)
          / logOptimalWealth r m σ w W 0 ω + M t ω := by
  have hzero : ∀ᵐ ω ∂μ, W 0 ω = 0 := by
    filter_upwards [(IsBrownianFamily.singleton hB).ae_zero_eq_zero] with ω h
    exact h ()
  -- the market, on the filtration with the null sets added
  have hFam : IsBrownianFamily (fun _ : Unit ↦ W) (ItoLocalMartingale.nullAugmentation ℱ μ) μ :=
    (IsBrownianFamily.singleton hB).nullAugmentation (μ := μ)
  have hBcFam : ∀ (_ : Unit) ω, Continuous fun t ↦ W t ω := fun _ ↦ hBc
  have h0null : nullsAlg mΩ μ ≤ ItoLocalMartingale.nullAugmentation ℱ μ 0 := by
    simp only [ItoLocalMartingale.nullAugmentation_apply]
    exact le_sup_right
  -- the market price of risk: the pointwise identity is its definition
  have hθS : ∀ (s : ℝ≥0) (ω : Ω),
      ∑ j : Unit, (fun (_ : Unit) (s : ℝ≥0) (ω : Ω) ↦ σ) j s ω
        * (fun (_ : Unit) (s : ℝ≥0) (ω : Ω) ↦ marketPriceOfRisk r m σ) j s ω
      = (fun (s : ℝ≥0) (_ : Ω) ↦ m) s ω - r := by
    intro s ω
    rw [Finset.univ_unique, Finset.sum_singleton, marketPriceOfRisk]
    field_simp
  -- the market's differentials, on the family the general theorem consumes
  have hSd : HasItoDifferential hFam T (bsStock S₀ m σ W)
      (fun s ω ↦ bsStock S₀ m σ W s ω * m) fun j s ω ↦ bsStock S₀ m σ W s ω * σ :=
    bsStock_hasItoDifferential hB hBc T
  have hNd : HasItoDifferential hFam T (logOptimalWealth r m σ w W)
      (fun s ω ↦ logOptimalWealth r m σ w W s ω * (r + marketPriceOfRisk r m σ ^ 2))
      fun j s ω ↦ logOptimalWealth r m σ w W s ω * marketPriceOfRisk r m σ :=
    logOptimalWealth_hasItoDifferential hB hBc hσ T
  have hNpos : ∀ t ω, 0 < logOptimalWealth r m σ w W t ω := by
    intro t ω
    rw [logOptimalWealth_eq hσ t ω]
    exact mul_pos hw (Real.exp_pos _)
  have hSall : ∀ i : Fin 2, HasItoDifferential hFam T
      (![bsStock S₀ m σ W, fun t _ ↦ bankAccount r t] i : ℝ≥0 → Ω → ℝ)
      (![fun s ω ↦ bsStock S₀ m σ W s ω * m, fun s _ ↦ r * bankAccount r s] i : ℝ≥0 → Ω → ℝ)
      (![fun j s ω ↦ bsStock S₀ m σ W s ω * σ, fun _ _ _ ↦ 0] i : Unit → ℝ≥0 → Ω → ℝ) := by
    intro i
    fin_cases i
    · exact hSd
    · exact bankAccount_hasItoDifferential hBcFam h0null hFam
  -- constant nonnegative holdings are self-financing (the const lemma's holdings differ
  -- only pointwise, so rebuild the bundle from its fields)
  have hSF : MathFinLib.ContinuousMarket.IsSelfFinancingPortfolio hFam T
      ![bsStock S₀ m σ W, fun t _ ↦ bankAccount r t]
      ![fun _ _ ↦ φ₀, fun _ _ ↦ ψ₀] := by
    obtain ⟨hp, b, σc, hdS, hdV⟩ :=
      MathFinLib.ContinuousMarket.isSelfFinancingPortfolio_const hBcFam hSall ![φ₀, ψ₀]
    refine ⟨fun i ↦ by fin_cases i <;> exact IsStronglyPredictable.const, b, σc, hdS, ?_⟩
    refine hdV.congr (ae_of_all _ fun ω t _ ↦ ?_)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
    all_goals simp
  -- admissibility and the integrable deflated initial value
  have hVpos : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ φ₀ * bsStock S₀ m σ W t ω + ψ₀ * bankAccount r t := by
    refine ae_of_all _ fun ω t _ ↦ ?_
    simp only [bsStock, bankAccount]
    exact add_nonneg (mul_nonneg hφ₀ (mul_nonneg (le_of_lt hS₀) (Real.exp_nonneg _)))
      (mul_nonneg hψ₀ (Real.exp_nonneg _))
  have hV0eq : (fun ω ↦ (φ₀ * bsStock S₀ m σ W 0 ω + ψ₀ * bankAccount r 0)
        / logOptimalWealth r m σ w W 0 ω)
      =ᵐ[μ] fun _ ↦ (φ₀ * S₀ + ψ₀) / w := by
    filter_upwards [hzero] with ω hω
    rw [bsStock, logOptimalWealth_eq hσ 0 ω, hω]
    simp [bankAccount]
  have hV0int : Integrable (fun ω ↦ (φ₀ * bsStock S₀ m σ W 0 ω + ψ₀ * bankAccount r 0)
        / logOptimalWealth r m σ w W 0 ω) μ :=
    (integrable_congr hV0eq).2 (integrable_const _)
  -- the numeraire differential restated against the instantiated θ
  have hNd' : HasItoDifferential hFam T (logOptimalWealth r m σ w W)
      (fun s ω ↦ logOptimalWealth r m σ w W s ω
        * (r + ∑ j : Unit, (fun (_ : Unit) (s : ℝ≥0) (ω : Ω) ↦ marketPriceOfRisk r m σ) j s ω ^ 2))
      (fun j s ω ↦ logOptimalWealth r m σ w W s ω
        * (fun (_ : Unit) (s : ℝ≥0) (ω : Ω) ↦ marketPriceOfRisk r m σ) j s ω) := by
    refine hNd.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
    rw [Finset.univ_unique, Finset.sum_singleton]
  exact wealth_div_exists_isSupermartingale hθS hBcFam h0null hSd hNd' hNpos hSF hVpos hV0int

end MathFinLibExamples.LogOptimalNumeraireScenario

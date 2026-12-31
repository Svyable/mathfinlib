/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.BlackScholes.American.Stopping.UsualFiltration.MarketPrice
public import MathFinLib.Models.BlackScholes.BlackScholesChooser
public import MathFinLib.Models.BlackScholes.PriceProcess
public import MathFinLib.Models.BlackScholes.ShoutFloorMonotonicity
public import MathFinLib.Models.ModelFree.PriceBounds
public import MathFinLib.Probability.Analysis.IndepFreezing
public import MathFinLib.Probability.Martingales.OptionalStopping

/-!
# The shout floor

X
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathFinLib.BlackScholes.AmericanPut.Stopping (dividendPutExercisePayoff)

namespace MathFinLib.Contracts

/-- The payoff at `T` of the put struck at the spot of date `t`, `max (S_t − S_T) 0`, on the
ex-dividend spot `S_u = e^{−qu} A_u` of a traded asset `A` that reinvests its dividends. -/
noncomputable def spotStruckPutPayoff (q : ℝ) (t T : ℝ≥0) : Payoff Unit :=
  .max (.sub (.mul (.const (Real.exp (-q * t))) (.obs () t))
    (.mul (.const (Real.exp (-q * T))) (.obs () T))) (.const 0)

/-- The put struck at the spot of the fixed date `t` and paid at `T`: what the holder of a shout
floor receives by shouting at `t ≤ T`. -/
noncomputable def spotStruckPut (q : ℝ) (t T : ℝ≥0) : Contract Unit :=
  .pay T (spotStruckPutPayoff q t T)

/-- The put with the initial strike `K` whose strike is reset at the fixed date `t ≤ T` to the
spot, if the spot is then above `K`. It pays the better of the two puts at `T`. -/
noncomputable def strikeResetPut (K q : ℝ) (t T : ℝ≥0) : Contract Unit :=
  .pay T (.max (dividendPutExercisePayoff K q T) (spotStruckPutPayoff q t T))

/-- The reset put is a put struck at the larger of `K` and the spot at the reset date. -/
theorem pathPV_strikeResetPut (K q : ℝ) (t T : ℝ≥0) (D : ℝ≥0 → ℝ) (s : Scenario Unit) :
    (strikeResetPut K q t T).pathPV D s =
      D T * max (max K (Real.exp (-q * t) * s () t) - Real.exp (-q * T) * s () T) 0 := by
  simp only [strikeResetPut, Contract.pathPV_pay, dividendPutExercisePayoff, spotStruckPutPayoff,
    Payoff.eval, ← max_sub_sub_right]
  exact congrArg _ (sup_sup_distrib_right _ _ _).symm

/-- A reset at maturity is worthless: the contract is the put struck at `K`. -/
theorem strikeResetPut_maturity_equiv (K q : ℝ) (T : ℝ≥0) :
    strikeResetPut K q T T ≈ .pay T (dividendPutExercisePayoff K q T) := by
  intro D s
  simp [strikeResetPut, Contract.pathPV_pay, dividendPutExercisePayoff, spotStruckPutPayoff,
    Payoff.eval]

namespace BlackScholes

/-- The exercise right of the shout floor with maturity `T`: shouting at `t ≤ T` is worth
`S_t P(T − t)`, with `S_t = e^{−qt} A_t` and `P` the at-the-money put per unit of spot. By
`priceAt_spotStruckPut` this is the market price at `t` of the put struck at `S_t`. -/
noncomputable def shoutFloorExercise (r q σ : ℝ) (T t : ℝ≥0) : Payoff Unit :=
  .mul (.const (shoutFloorAtmPut r q σ (T - t))) (.mul (.const (Real.exp (-q * t))) (.obs () t))

private theorem shoutFloorAtmPut_zero (r q σ : ℝ) : shoutFloorAtmPut r q σ 0 = 0 := by
  simp [shoutFloorAtmPut, bsDivPutFormula, bsPutFormula, bsd2, bsd1]

private theorem shoutFloorAtmPut_nonneg {r q σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 ≤ τ) :
    0 ≤ shoutFloorAtmPut r q σ τ := by
  rcases hτ.eq_or_lt with rfl | h
  · exact (shoutFloorAtmPut_zero r q σ).ge
  · exact mul_nonneg (Real.exp_pos _).le (bsPutFormula_nonneg_of_pos one_pos one_pos hσ h)

/-- For `r ≤ q`, waiting for `t` costs at least the dividends: `e^{−qt} P(T − t) ≤ P(T)`. -/
private theorem exp_mul_shoutFloorAtmPut_le {r q σ T t : ℝ} (hrq : r ≤ q) (hσ : 0 < σ)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    Real.exp (-q * t) * shoutFloorAtmPut r q σ (T - t) ≤ shoutFloorAtmPut r q σ T := by
  rcases htT.eq_or_lt with rfl | h
  · simpa [shoutFloorAtmPut_zero] using shoutFloorAtmPut_nonneg (r := r) (q := q) hσ ht
  have hg := (shoutFloor_g_strictMonoOn hrq hσ).monotoneOn (Set.mem_Ioi.2 (sub_pos.2 h))
    (Set.mem_Ioi.2 (ht.trans_lt h)) (sub_le_self T ht)
  have he : Real.exp (-q * t) = Real.exp (-(q * T)) * Real.exp (q * (T - t)) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ = Real.exp (-(q * T)) * (Real.exp (q * (T - t)) * shoutFloorAtmPut r q σ (T - t)) := by
        rw [he, mul_assoc]
    _ ≤ Real.exp (-(q * T)) * (Real.exp (q * T) * shoutFloorAtmPut r q σ T) :=
        mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ Q : Measure Ω}
  [IsProbabilityMeasure μ] {S m r q σ : ℝ} {t T : ℝ≥0}

omit [IsProbabilityMeasure μ] in
private theorem deflated_eq (hWmeas : ∀ t, Measurable (W t)) (t : ℝ≥0) (ω : Ω) :
    (market μ hWmeas S m r σ).deflated () t ω =
      Real.exp (-r * t) * (market μ hWmeas S m r σ).asset () t ω := by
  simp [Market.deflated, market, Real.exp_neg, div_eq_inv_mul]

private theorem priceAt_spotStruckPut_constGirsanovMeasure (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hS : 0 < S) (hσ : 0 < σ) (ht : t < T) :
    (market μ hWmeas S m r σ).priceAt (constGirsanovMeasure hW hWmeas ((m - r) / σ) T) t
        (spotStruckPut q t T)
      =ᵐ[constGirsanovMeasure hW hWmeas ((m - r) / σ) T] fun ω ↦
        shoutFloorAtmPut r q σ (T - t) *
          (Real.exp (-q * t) * (market μ hWmeas S m r σ).asset () t ω) := by
  let M := market μ hWmeas S m r σ
  let G := constGirsanovMeasure hW hWmeas ((m - r) / σ) T
  let B := girsanovDriver W ((m - r) / σ) T
  let τ : ℝ := T - t
  have htT : (t : ℝ) < T := NNReal.coe_lt_coe.2 ht
  have : IsProbabilityMeasure G := constGirsanovMeasure_isProbabilityMeasure hW hWmeas _ T
  have hB : IsFilteredPreBrownian B M.𝓕 G :=
    isFilteredPreBrownian_girsanovDriver hW hWmeas (hW.isFilteredPreBrownian hWmeas) _ T
  let Z (ω : Ω) := (B T ω - B t ω) / Real.sqrt (T - t)
  have hZ : BSCallHyp G 1 1 (r - q) σ τ Z :=
    ⟨⟨one_pos, hσ, sub_pos.2 htT, scaled_increment_law hB.toIsPreBrownianReal htT⟩, one_pos⟩
  let X (ω : Ω) := Real.exp (-q * t) * M.deflated () t ω
  let Y (ω : Ω) := Real.exp (-(q * τ)) *
    (Real.exp (-(r - q) * τ) * max (1 - bsTerminal 1 (r - q) σ τ (Z ω)) 0)
  have hYE : ∫ ω, Y ω ∂G = shoutFloorAtmPut r q σ τ := by
    rw [integral_const_mul, bs_put_formula hZ, shoutFloorAtmPut, bsDivPutFormula, bsPutFormula,
      neg_mul]
  have hpos (ω : Ω) : 0 ≤ M.asset () t ω := pathAssets_nonneg W hS.le m σ t ω
  have hfac (ω : Ω) : (spotStruckPut q t T).pathPV (fun s ↦ M.deflator s ω)
      (scenarioAt M.asset ω) = X ω * Y ω := by
    have h1 := pathAssets_eq_girsanovDriver (W := W) (S_0 := S) (m := m) (r := r) hσ.ne'
      (le_refl T) ω
    have h2 := pathAssets_eq_girsanovDriver (W := W) (S_0 := S) (m := m) (r := r) hσ.ne'
      ht.le ω
    have h3 : M.asset () T ω = M.asset () t ω * bsTerminal 1 r σ τ (Z ω) := by
      change pathAssets S m σ W () T ω = pathAssets S m σ W () t ω * _
      rw [h1, h2]
      exact pathAssets_eq_mul_bsTerminal B htT S r σ ω
    have h4 : Real.exp (-q * T) * bsTerminal 1 r σ τ (Z ω) =
        Real.exp (-q * t) * bsTerminal 1 (r - q) σ τ (Z ω) := by
      simp only [bsTerminal, one_mul, ← Real.exp_add, τ]
      ring_nf
    have h5 : Real.exp (-r * T) =
        Real.exp (-r * t) * (Real.exp (-(q * τ)) * Real.exp (-(r - q) * τ)) := by
      simp only [← Real.exp_add, τ]
      ring_nf
    simp only [spotStruckPut, spotStruckPutPayoff, Contract.pathPV_pay, Payoff.eval, scenarioAt,
      X, Y]
    rw [show M.deflator T ω = _ from deflator_market μ hWmeas S m r σ T ω,
      show M.deflated () t ω = _ from deflated_eq hWmeas t ω, h3,
      show Real.exp (-q * t) * M.asset () t ω -
          Real.exp (-q * T) * (M.asset () t ω * bsTerminal 1 r σ τ (Z ω)) =
        (Real.exp (-q * t) * M.asset () t ω) * (1 - bsTerminal 1 (r - q) σ τ (Z ω)) by
          linear_combination (-M.asset () t ω) * h4,
      ← mul_zero (Real.exp (-q * t) * M.asset () t ω),
      ← mul_max_of_nonneg _ _ (mul_nonneg (Real.exp_pos _).le (hpos ω)), mul_zero, h5]
    ring
  have hc : Continuous fun y : ℝ ↦ Real.exp (-(q * τ)) * (Real.exp (-(r - q) * τ) *
      max (1 - bsTerminal 1 (r - q) σ τ (y / Real.sqrt (T - t))) 0) := by
    unfold bsTerminal
    fun_prop
  have hΔ : Measurable (B T - B t) :=
    ((hB.stronglyAdapted T).measurable.mono (M.𝓕.le T) le_rfl).sub
      ((hB.stronglyAdapted t).measurable.mono (M.𝓕.le t) le_rfl)
  have hYm : StronglyMeasurable[MeasurableSpace.comap (B T - B t) inferInstance] Y :=
    hc.stronglyMeasurable.comp_measurable (comap_measurable _)
  have hXm : StronglyMeasurable[M.𝓕 t] X := (M.stronglyAdapted_deflated () t).const_mul _
  have hXi : Integrable X G := by
    have h := ((isPricingMeasure_constGirsanovMeasure hW hWmeas (S_0 := S) (m := m) (r := r)
      hσ.ne' (le_refl T)).martingale ()).integrable t
    rw [min_eq_left ht.le] at h
    exact h.const_mul _
  have hYi : Integrable Y G := by
    refine .of_bound (hYm.mono hΔ.comap_le).aestronglyMeasurable
      (Real.exp (-(q * τ)) * Real.exp (-(r - q) * τ)) (ae_of_all _ fun ω ↦ ?_)
    have h1 : 0 ≤ bsTerminal 1 (r - q) σ τ (Z ω) := by unfold bsTerminal; positivity
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Y, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (max_le (by linarith) zero_le_one)
  have hce := condExp_mul_of_indep (M.𝓕.le t) hΔ.comap_le (hB.indep t T ht.le) hXm hYm hXi hYi
  filter_upwards [hce] with ω h
  change G[fun ω' ↦ (spotStruckPut q t T).pathPV (fun s ↦ M.deflator s ω')
    (scenarioAt M.asset ω') | M.𝓕 t] ω / M.deflator t ω = _
  rw [funext hfac]
  change G[X * Y | M.𝓕 t] ω / _ = _
  rw [h, hYE, show M.deflator t ω = _ from deflator_market μ hWmeas S m r σ t ω,
    div_eq_iff (Real.exp_pos _).ne']
  simp only [X]
  rw [show M.deflated () t ω = _ from deflated_eq hWmeas t ω]
  ring

/-- **What a shout pays is a market price.** At a fixed date `t ≤ T` the put struck at the spot
`S_t = e^{−qt} A_t` and paid at `T` is priced at `S_t P(T − t)` (`shoutFloorExercise`), almost
surely under every pricing measure up to `T`. -/
theorem priceAt_spotStruckPut (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (hWcont : ∀ ω, Continuous fun t ↦ W t ω) (hS : 0 < S) (hσ : 0 < σ) (ht : t ≤ T)
    (hQ : (market μ hWmeas S m r σ).IsPricingMeasure T Q) :
    let M := market μ hWmeas S m r σ
    M.priceAt Q t (spotStruckPut q t T) =ᵐ[Q]
      fun ω ↦ (shoutFloorExercise r q σ T t).eval (scenarioAt M.asset ω) := by
  rcases ht.eq_or_lt with rfl | h
  · refine ae_of_all _ fun ω ↦ ?_
    simp [Market.priceAt, spotStruckPut, spotStruckPutPayoff, Contract.pathPV_pay, Payoff.eval,
      shoutFloorExercise, shoutFloorAtmPut_zero]
  · exact priceAt_eq_of_constGirsanovMeasure hW hWmeas hWcont hS hσ ht hQ
      (by simp [spotStruckPut, Contract.FixedDated])
      (by simp [spotStruckPut, spotStruckPutPayoff, Contract.obsList, Payoff.obsList, ht])
      (by simp [spotStruckPut, Contract.dates])
      (v := fun x ↦ shoutFloorAtmPut r q σ (T - t) * (Real.exp (-q * t) * x)) (by fun_prop)
      (priceAt_spotStruckPut_constGirsanovMeasure hW hWmeas hS hσ h)

omit [IsProbabilityMeasure μ] in
private theorem exerciseValue_shoutFloor (hWmeas : ∀ t, Measurable (W t)) (t : ℝ≥0) (ω : Ω) :
    (market μ hWmeas S m r σ).exerciseValue (shoutFloorExercise r q σ T) t ω =
      Real.exp (-q * t) * shoutFloorAtmPut r q σ (T - t) *
        (market μ hWmeas S m r σ).deflated () t ω := by
  rw [Market.exerciseValue, deflator_market, deflated_eq]
  simp only [shoutFloorExercise, Payoff.eval, scenarioAt]
  ring

omit [IsProbabilityMeasure μ] in
/-- The asset starts at `S` under every pricing measure, singular or not to `μ` beyond `T`. -/
private theorem deflated_zero (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    (hQ : (market μ hWmeas S m r σ).IsPricingMeasure T Q) :
    (market μ hWmeas S m r σ).deflated () 0 =ᵐ[Q] fun _ ↦ S := by
  let M := market μ hWmeas S m r σ
  have h : M.asset () 0 =ᵐ[Q] fun _ ↦ S := ae_eq_of_ae_eq_trim (hm := M.𝓕.le T)
    (hQ.ac.ae_le (ae_eq_trim_of_measurable (M.𝓕.le T)
      ((M.asset_adapted () 0).mono (M.𝓕.mono zero_le)).measurable measurable_const
      (ae_asset_zero_eq hW hWmeas .rfl)))
  filter_upwards [h] with ω hω
  rw [deflated_eq, hω]
  simp

omit [IsProbabilityMeasure μ] in
/-- No date of shouting is worth more than the at-the-money put with the whole life left. -/
theorem integral_exerciseValue_shoutFloor_le (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t ↦ W t ω) (hS : 0 ≤ S)
    (hσ : 0 < σ) (hrq : r ≤ q) (hQ : (market μ hWmeas S m r σ).IsPricingMeasure T Q)
    (θ : StoppingRule (market μ hWmeas S m r σ).𝓕 T) :
    ∫ ω, (market μ hWmeas S m r σ).exerciseValue (shoutFloorExercise r q σ T) (θ.time ω) ω ∂Q ≤
      S * shoutFloorAtmPut r q σ T := by
  let M := market μ hWmeas S m r σ
  have := hQ.isProb
  let N (t : ℝ≥0) := M.deflated () (min t T)
  have hN : Martingale N M.𝓕 Q := hQ.martingale ()
  have hNc (ω : Ω) : IsRightContinuous (N · ω) := fun a ↦ by
    have h : Continuous fun t ↦ N t ω := by
      have := hWcont ω
      simp only [N, M, deflated_market]
      fun_prop
    exact h.continuousAt.continuousWithinAt
  have hstop : MeasureTheory.stoppedProcess N (fun ω ↦ (θ.time ω : WithTop ℝ≥0)) T =
      fun ω ↦ M.deflated () (θ.time ω) ω := by
    funext ω
    rw [stoppedProcess_coe, min_eq_right (θ.le_horizon ω)]
    simp only [N, min_eq_left (θ.le_horizon ω)]
  have hi := (hN.stoppedProcess hNc θ.stopping).integrable T
  have hm := hN.integral_stoppedProcess hNc θ.stopping T
  rw [hstop] at hi hm
  have h0 : ∫ ω, N 0 ω ∂Q = S := by
    rw [integral_congr_ae (g := fun _ ↦ S) (by simpa [N] using deflated_zero hW hWmeas hQ)]
    simp
  have hpos (t : ℝ≥0) (ω : Ω) : 0 ≤ M.deflated () t ω :=
    div_nonneg (pathAssets_nonneg W hS m σ t ω) (M.numeraire_pos t ω).le
  calc _ ≤ ∫ ω, shoutFloorAtmPut r q σ T * M.deflated () (θ.time ω) ω ∂Q := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_) (hi.const_mul _)
          (ae_of_all _ fun ω ↦ ?_)
        · simp only [exerciseValue_shoutFloor]
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (shoutFloorAtmPut_nonneg hσ
            (sub_nonneg.2 (NNReal.coe_le_coe.2 (θ.le_horizon ω))))) (hpos _ ω)
        · simp only [exerciseValue_shoutFloor]
          exact mul_le_mul_of_nonneg_right (exp_mul_shoutFloorAtmPut_le hrq hσ
            (θ.time ω).coe_nonneg (NNReal.coe_le_coe.2 (θ.le_horizon ω))) (hpos _ ω)
    _ = _ := by rw [integral_const_mul, hm, h0, mul_comm]

omit [IsProbabilityMeasure μ] in
/-- Shouting at once is worth `S P(T)`, whatever the rate and the dividend yield. -/
theorem integral_exerciseValue_shoutFloor_zero (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hQ : (market μ hWmeas S m r σ).IsPricingMeasure T Q) :
    ∫ ω, (market μ hWmeas S m r σ).exerciseValue (shoutFloorExercise r q σ T)
        ((StoppingRule.zero (market μ hWmeas S m r σ).𝓕 T).time ω) ω ∂Q =
      S * shoutFloorAtmPut r q σ T := by
  have := hQ.isProb
  have h : (fun ω ↦ (market μ hWmeas S m r σ).exerciseValue (shoutFloorExercise r q σ T)
      ((StoppingRule.zero (market μ hWmeas S m r σ).𝓕 T).time ω) ω) =ᵐ[Q]
        fun _ ↦ S * shoutFloorAtmPut r q σ T := by
    filter_upwards [deflated_zero hW hWmeas hQ] with ω hω
    simp [StoppingRule.zero, StoppingRule.constant, exerciseValue_shoutFloor, hω, mul_comm]
  rw [integral_congr_ae h]
  simp

omit [IsProbabilityMeasure μ] in
/-- **The shout floor is the at-the-money put.** For `r ≤ q`, the American price of the right to
receive, at a stopping time `θ ≤ T` of the holder's choosing, `S_θ P(T − θ)` is `S P(T)`. -/
theorem americanPrice_shoutFloorExercise (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t ↦ W t ω) (hS : 0 ≤ S)
    (hσ : 0 < σ) (hrq : r ≤ q) (hQ : (market μ hWmeas S m r σ).IsPricingMeasure T Q) :
    (market μ hWmeas S m r σ).americanPrice Q (shoutFloorExercise r q σ T) T =
      S * shoutFloorAtmPut r q σ T := by
  have hC := integral_exerciseValue_shoutFloor_le hW hWmeas hWcont hS hσ hrq hQ
  exact le_antisymm (Market.americanPrice_le hC)
    ((integral_exerciseValue_shoutFloor_zero hW hWmeas hQ).ge.trans
      (Market.integral_le_americanPrice hC (.zero _ T)))

end BlackScholes

end MathFinLib.Contracts

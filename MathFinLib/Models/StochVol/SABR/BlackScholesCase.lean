/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.StochVol.SABR.Model
public import MathFinLib.Probability.Brownian.SDE.LinearEquation
public import MathFinLib.Probability.Brownian.ExitTime
public import MathFinLib.Probability.Brownian.Ito.Filtered.StoppedIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula

/-!
# The degenerate SABR parameters are Black-Scholes

At the corner of the SABR parameter space where the volatility of volatility vanishes and the
exponent is one, the volatility process is the constant `α`, and the equation of the absorbed
SABR forward becomes the driftless Black-Scholes equation `dF = α F dW` driven by
`W = ρ Z + √(1 - ρ²) Z'`. The corner is missing from the well-posedness of the model
(`SABR/WellPosedness.lean`): existence and uniqueness there are for `β < 1`, because the
Lamperti transform degenerates at `β = 1`. The endpoint instead reduces to the linear equation,
which the library solves completely (`Probability/Brownian/SDE/LinearEquation.lean`), so no new
machinery is needed.

The absorption clause is what makes the reduction exact. After the forward first hits zero the
integrand `α F` vanishes, so both sides of the equation freeze at zero, and the equation holds
past the absorption time without saying so. Uniqueness runs the linear equation on the stopped
process and reads the exit from `(0, ∞)` off it: the Black-Scholes forward never reaches zero,
so a first zero is impossible.

## Main definitions

* `bsForward`: the driftless Black-Scholes forward of volatility `α` driven by
  `W = ρ Z + √(1 - ρ²) Z'`, started at `f₀` on every path.

## Main results

* `isAbsorbedSABR_bsForward`: the Black-Scholes forward is an absorbed SABR forward at
  `ν = 0`, `β = 1`.
* `IsAbsorbedSABR.ae_eq_bsForward`: it is the only one. Every absorbed SABR forward at
  `ν = 0`, `β = 1` equals the Black-Scholes forward almost surely at all times of `[0, T]`.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [Hagan et al., *Managing smile risk*][HaganKumarLesniewskiWoodward2002], the limiting cases of
  the model
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 4.4

## Tags

SABR model, Black-Scholes model, degenerate parameters, geometric Brownian motion, absorption,
MSC 60H10, MSC 91G20
-/

@[expose] public section

noncomputable section
namespace MathFinLib.SABR

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.AdaptedDrift (driftPath)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {Z Z' F : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ρ α f₀ : ℝ}

/-- The driftless Black-Scholes forward of volatility `α` driven by `W = ρ Z + √(1 - ρ²) Z'`,
started at `f₀`: `f₀ exp(-α²t/2 + α(W t - W 0))`. Subtracting `W 0` puts the start at `f₀` on
every path, where the Black-Scholes path of `W` itself has it only almost surely. This is the
relative (shifted-noise) form of `BlackScholes.pathAssets f₀ 0 α`: that object starts at `f₀`
only almost surely and does not absorb the `W 0` shift, so the `initial` field of
`IsAbsorbedSABR`, which is pointwise, is composed here from `gbmValue` directly. -/
def bsForward (ρ α f₀ : ℝ) (Z Z' : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  gbmValue f₀ 0 α t (correlatedNoise ρ Z Z' t ω - correlatedNoise ρ Z Z' 0 ω)

omit mΩ in
theorem bsForward_eq (ρ α f₀ : ℝ) (Z Z' : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    bsForward ρ α f₀ Z Z' t ω
      = f₀ * Real.exp ((0 - α ^ 2 / 2) * t
        + α * (correlatedNoise ρ Z Z' t ω - correlatedNoise ρ Z Z' 0 ω)) :=
  rfl

omit mΩ in
/-- The volatility at `ν = 0` is the constant `α`. -/
theorem sabrVol_const_zero (α : ℝ) (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    sabrVol α 0 Z t ω = α := by
  rw [sabrVol_eq]
  simp

omit mΩ in
theorem bsForward_pos (ρ α : ℝ) {f₀ : ℝ} (hf₀ : 0 < f₀) (Z Z' : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < bsForward ρ α f₀ Z Z' t ω := by
  rw [bsForward_eq]
  positivity

omit [IsProbabilityMeasure μ] in
/-- The Black-Scholes forward is adapted. -/
theorem stronglyAdapted_bsForward (h : IsBrownianFamily ![Z, Z'] ℱ μ) (hρ : |ρ| ≤ 1) :
    StronglyAdapted ℱ (bsForward ρ α f₀ Z Z') := by
  have hW := (h.correlated_brownian hρ).stronglyAdapted
  have hW₀ : ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] fun ω ↦ correlatedNoise ρ Z Z' 0 ω := fun t ↦
    ((h.correlated_brownian hρ).stronglyAdapted 0).mono (ℱ.mono zero_le)
  intro t
  exact (show Continuous (gbmValue f₀ 0 α t) by unfold gbmValue; fun_prop).comp_stronglyMeasurable
    ((hW t).sub (hW₀ t))

omit [IsProbabilityMeasure μ] mΩ in
theorem continuous_bsForward (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) (ω : Ω) :
    Continuous fun t ↦ bsForward ρ α f₀ Z Z' t ω := by
  rw [show (fun t ↦ bsForward ρ α f₀ Z Z' t ω) = fun t : ℝ≥0 ↦ gbmValue f₀ 0 α t
      (correlatedNoise ρ Z Z' t ω - correlatedNoise ρ Z Z' 0 ω) from rfl]
  have hWc : Continuous fun t : ℝ≥0 ↦
      correlatedNoise ρ Z Z' t ω - correlatedNoise ρ Z Z' 0 ω :=
    (continuous_correlatedNoise (ρ := ρ) hZc hZc' ω).sub continuous_const
  have hg : Continuous fun p : ℝ × ℝ ↦ gbmValue f₀ 0 α p.1 p.2 := by
    unfold gbmValue
    fun_prop
  exact hg.comp (NNReal.continuous_coe.prodMk hWc)

omit [IsProbabilityMeasure μ] mΩ in
/-- On a path with `W 0 = 0` the forward is the Black-Scholes path of `W`. -/
private theorem bsForward_eq_geometric {ω : Ω} (h0 : correlatedNoise ρ Z Z' 0 ω = 0) (t : ℝ≥0) :
    bsForward ρ α f₀ Z Z' t ω
      = f₀ * Real.exp ((0 - 1 / 2 * ∑ _j : Unit, α ^ 2) * t
        + ∑ _j : Unit, α * correlatedNoise ρ Z Z' t ω) := by
  rw [bsForward_eq, h0, sub_zero]
  congr 2
  rw [Fintype.sum_unique, Fintype.sum_unique]
  ring

/-- **The Black-Scholes forward is an absorbed SABR forward at `ν = 0`, `β = 1`.** Let `W` be
`ρ Z + √(1 - ρ²) Z'`, with both Brownian motions continuous on every path. The driftless
Black-Scholes forward of volatility `α` driven by `W`, started at `f₀ > 0`, has the property
`IsAbsorbedSABR` at `ν = 0`, `β = 1`, on every horizon. It never reaches zero, so the absorption
clause is empty. -/
theorem isAbsorbedSABR_bsForward (h : IsBrownianFamily ![Z, Z'] ℱ μ)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω)
    (hρ : |ρ| ≤ 1) (α : ℝ) {f₀ : ℝ} (hf₀ : 0 < f₀) (T : ℝ≥0) :
    IsAbsorbedSABR h hZc (β := (1 : ℝ)) (hβ := by norm_num) (ν := 0) hρ α f₀ T
      (bsForward ρ α f₀ Z Z') := by
  have hW := h.correlated_brownian hρ
  have hWc := continuous_correlatedNoise (ρ := ρ) hZc hZc'
  have hFad : StronglyAdapted ℱ (bsForward ρ α f₀ Z Z') := stronglyAdapted_bsForward h hρ
  have hFc : ∀ ω, Continuous fun t ↦ bsForward ρ α f₀ Z Z' t ω :=
    fun ω ↦ continuous_bsForward hZc hZc' ω
  have hFpos : ∀ t ω, 0 < bsForward ρ α f₀ Z Z' t ω :=
    fun t ω ↦ bsForward_pos (ρ := ρ) (α := α) hf₀ Z Z' t ω
  -- the Black-Scholes path of `W` solves the driftless linear equation; read the equation off
  -- its differential
  obtain ⟨x, a', σ', hσ', hx, ha', hai, hae, hσe, he⟩ :=
    (isScalarSDESolution_geometric (IsBrownianFamily.singleton hW) (fun _ ω ↦ hWc ω)
        (measurable_const (a := f₀)) (m := 0) (v := fun _ : Unit ↦ α) T).hasItoDifferential
      (fun _ ω ↦ hWc ω) (measurable_snd.const_mul 0)
  have hW0 : correlatedNoise ρ Z Z' 0 =ᵐ[μ] fun _ ↦ (0:ℝ) :=
    ((IsBrownianFamily.singleton hW).law ()).eval_zero_ae_eq_zero
  have hInt0 : ∀ᵐ ω ∂μ,
      localItoMod ((IsBrownianFamily.singleton hW).filtered ()) (hσ' ()) 0 ω = 0 :=
    localItoMod_zero_ae ((IsBrownianFamily.singleton hW).filtered ()) (fun ω ↦ hWc ω) (hσ' ())
  have hx₀ : ∀ᵐ ω ∂μ, x ω = f₀ := by
    filter_upwards [he, hInt0, hW0] with ω h1 h2 h3
    have h0 := h1 0 zero_le
    simp only [driftPath, h2, h3, Fintype.sum_unique, NNReal.coe_zero, mul_zero, add_zero,
      Real.exp_zero, mul_one] at h0
    rw [show (Set.Ioc (0:ℝ≥0) (0:ℝ≥0)) = (∅ : Set ℝ≥0) from by simp, setIntegral_empty,
      add_zero] at h0
    exact h0.symm
  have hAd0 : ∀ᵐ ω ∂μ, ∀ t ≤ T, driftPath a' t ω = 0 := by
    filter_upwards [hae] with ω h1 t ht
    rw [driftPath_congr_ae (v := fun s ω ↦ (0:ℝ) * (f₀ * Real.exp
      ((0 - 1 / 2 * ∑ _j : Unit, α ^ 2) * s
        + ∑ _j : Unit, α * correlatedNoise ρ Z Z' s ω))) h1 ht]
    simp [driftPath]
  have hPSI : PathwiseSquareIntegrable ℱ T
      (fun t ω ↦ α * bsForward ρ α f₀ Z Z' t ω) :=
    .ofContinuous (fun t ↦ (stronglyMeasurable_const).mul (hFad t))
      (fun ω ↦ continuous_const.mul (hFc ω))
  have hσI : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      localItoMod ((IsBrownianFamily.singleton hW).filtered ()) hPSI t ω
      = localItoMod ((IsBrownianFamily.singleton hW).filtered ()) (hσ' ()) t ω := by
    refine localItoMod_congr ((IsBrownianFamily.singleton hW).filtered ()) (fun ω ↦ hWc ω)
      (hσ' ()) hPSI ?_
    filter_upwards [hσe (), hW0] with ω h1 h2
    filter_upwards [h1] with s h1s
    rw [h1s, bsForward_eq_geometric h2]
  have heq : ∀ᵐ ω ∂μ, ∀ t ≤ T, bsForward ρ α f₀ Z Z' t ω
      = f₀ + localItoMod ((IsBrownianFamily.singleton hW).filtered ()) hPSI t ω := by
    filter_upwards [he, hx₀, hAd0, hσI, hW0] with ω h1 hx0 hA0 hI h2
    intro t ht
    have h3 := h1 t ht
    rw [bsForward_eq_geometric h2, h3, hx0, hA0 t ht, hI t ht]
    rw [Fintype.sum_unique, add_zero]
  have Ψ := pathwiseSquareIntegrable_sabr (T := T) (α := α) (ν := 0)
    (by norm_num : (0:ℝ) ≤ 1) h.left_adapted hZc hFad hFc
  have hΨI : ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hW Ψ t ω = localItoMod hW hPSI t ω :=
    localItoMod_congr hW hWc hPSI Ψ
      (Eventually.of_forall fun ω ↦ ae_of_all _ fun s ↦ by
        rw [sabrVol_const_zero, Real.rpow_one])
  refine ⟨hFad, hFc, fun t ω ↦ (hFpos t ω).le, fun ω ↦ ?_,
    fun ω s t _ hs ↦ ?_, ?_⟩
  · simp [bsForward_eq]
  · exact absurd (hs ▸ hFpos s ω) (lt_irrefl 0)
  · filter_upwards [heq, hΨI] with ω h1 h2
    intro t ht hpos
    rw [h1 t ht, ← h2 t ht]

/-- **Pathwise uniqueness at the endpoint.** An absorbed SABR forward at `ν = 0`, `β = 1` is the
Black-Scholes forward: almost surely `F t = bsForward ρ α f₀ Z Z' t` at all times of `[0, T]` at
once. No moment of `F` is assumed. The proof stops the forward at its exit from `(0, ∞)`, runs
the driftless linear equation on the stopped process, and reads off that the exit time is the
whole horizon, because the Black-Scholes forward never reaches zero. -/
theorem IsAbsorbedSABR.ae_eq_bsForward {h : IsBrownianFamily ![Z, Z'] ℱ μ}
    {hZc : ∀ ω, Continuous fun t ↦ Z t ω} {hρ : |ρ| ≤ 1}
    (hF : IsAbsorbedSABR h hZc (β := (1 : ℝ)) (hβ := by norm_num) (ν := 0) hρ α f₀ T F)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) (hf₀ : 0 < f₀) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, F t ω = bsForward ρ α f₀ Z Z' t ω := by
  obtain ⟨hFad, hFc, hFnn, hF0, -, hFeq⟩ := hF
  have hW := h.correlated_brownian hρ
  have hWc := continuous_correlatedNoise (ρ := ρ) hZc hZc'
  have hW0 : correlatedNoise ρ Z Z' 0 =ᵐ[μ] fun _ ↦ (0:ℝ) :=
    ((IsBrownianFamily.singleton hW).law ()).eval_zero_ae_eq_zero
  have hBfam := IsBrownianFamily.singleton hW
  have hBc : ∀ (_ : Unit) ω, Continuous fun t ↦ correlatedNoise ρ Z Z' t ω := fun _ ↦ hWc
  have hPSI : PathwiseSquareIntegrable ℱ T (fun t ω ↦ α * F t ω) :=
    .ofContinuous (fun t ↦ (stronglyMeasurable_const).mul (hFad t))
      (fun ω ↦ continuous_const.mul (hFc ω))
  have φ := pathwiseSquareIntegrable_sabr (T := T) (α := α) (ν := 0)
    (by norm_num : (0:ℝ) ≤ 1) h.left_adapted hZc hFad hFc
  have hCongr : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      localItoMod hW hPSI t ω = localItoMod hW φ t ω :=
    localItoMod_congr hW hWc φ hPSI (Eventually.of_forall fun ω ↦
      ae_of_all _ fun s ↦ by rw [sabrVol_const_zero, Real.rpow_one])
  have hτ := isStop_exitCap (V := Set.Ioi (0:ℝ)) (T := T) isOpen_Ioi hFad hFc
  have hτle : ∀ ω, exitCap T F (Set.Ioi 0) ω ≤ T := exitCap_le F (Set.Ioi 0)
  have hψ := hPSI.stopFactor_mul hτ
  have hStopI : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      localItoMod ((IsBrownianFamily.singleton hW).filtered ()) hψ t ω
      = localItoMod hW hPSI (min t (exitCap T F (Set.Ioi 0) ω)) ω :=
    localItoMod_stop hW hWc hPSI hψ hτ (Eventually.of_forall fun _ ↦
      ae_of_all _ fun _ ↦ rfl)
  -- the stopped forward solves the driftless linear equation
  have hXstop : ∀ᵐ ω ∂μ, ∀ t ≤ T, F (min t (exitCap T F (Set.Ioi 0) ω)) ω
      = f₀ + driftPath (fun _ _ ↦ (0:ℝ)) t ω
        + localItoMod ((IsBrownianFamily.singleton hW).filtered ()) hψ t ω := by
    filter_upwards [hFeq, hCongr, hStopI] with ω h1 h2 h3
    intro t ht
    have hle : min t (exitCap T F (Set.Ioi 0) ω) ≤ T :=
      (min_le_right _ _).trans (hτle ω)
    have hpos : ∀ s < min t (exitCap T F (Set.Ioi 0) ω), 0 < F s ω := fun s hs ↦
      Set.mem_Ioi.mp (mem_of_lt_exitCap (hs.trans_le (min_le_right _ _)))
    rw [h1 (min t (exitCap T F (Set.Ioi 0) ω)) hle hpos,
      ← h2 (min t (exitCap T F (Set.Ioi 0) ω)) hle, ← h3 t ht]
    simp only [driftPath, setIntegral_const, smul_zero, add_zero]
  have hHDstop : HasItoDifferential hBfam T
      (fun t ω ↦ F (min t (exitCap T F (Set.Ioi 0) ω)) ω)
      (fun _ _ ↦ (0:ℝ))
      (fun (_ : Unit) s ω ↦ stopFactor (exitCap T F (Set.Ioi 0)) (s, ω) * (α * F s ω)) := by
    refine HasItoDifferential.of_eq (measurable_const (a := f₀)) (PredictableMemLp.const 0)
      (fun _ ↦ hψ) (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) ?_
    filter_upwards [hXstop] with ω h1 t ht
    rw [h1 t ht, Fintype.sum_unique]
  -- the stopped integrand is α times the stopped forward, because after the first zero the
  -- forward stays at zero
  have hFτ0 : ∀ ω : Ω, exitCap T F (Set.Ioi 0) ω < T → F (exitCap T F (Set.Ioi 0) ω) ω = 0 := by
    intro ω hlt
    rcases exitCap_cases (V := Set.Ioi (0:ℝ)) isOpen_Ioi (hFc ω) with hc | hc
    · exact absurd hlt (by rw [hc.1]; exact lt_irrefl T)
    · exact le_antisymm (le_of_not_gt fun h' ↦ hc (Set.mem_Ioi.2 h')) (hFnn _ ω)
  have hstopEq : ∀ (s : ℝ≥0) (ω : Ω), s ≤ T →
      stopFactor (exitCap T F (Set.Ioi 0)) (s, ω) * (α * F s ω)
        = α * F (min s (exitCap T F (Set.Ioi 0) ω)) ω := by
    intro s ω hs
    by_cases hsτ : s ≤ exitCap T F (Set.Ioi 0) ω
    · simp [stopFactor_apply, hsτ]
    · simp only [stopFactor_apply, hsτ, ite_false, min_eq_right (not_le.1 hsτ).le, zero_mul]
      rw [hFτ0 ω (lt_of_lt_of_le (not_le.1 hsτ) hs), mul_zero]
  have hHDmul : HasItoDifferential hBfam T (fun t ω ↦ F (min t (exitCap T F (Set.Ioi 0) ω)) ω)
      (fun s ω ↦ (0:ℝ) * F (min s (exitCap T F (Set.Ioi 0) ω)) ω)
      (fun (_ : Unit) s ω ↦ α * F (min s (exitCap T F (Set.Ioi 0) ω)) ω) := by
    refine hHDstop.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by rw [zero_mul]) ?_
    refine fun _ ↦ ?_
    refine Eventually.of_forall fun ω ↦ ?_
    refine (ae_restrict_iff' (measurableSet_Ioc (a := (0:ℝ≥0)) (b := T))).2 ?_
    exact Eventually.of_forall fun s hs ↦ hstopEq s ω hs.2
  have hGbmStop : ∀ᵐ ω ∂μ, ∀ t ≤ T, F (min t (exitCap T F (Set.Ioi 0) ω)) ω
      = f₀ * Real.exp ((0 - 1 / 2 * ∑ _j : Unit, α ^ 2) * t
        + ∑ _j : Unit, α * correlatedNoise ρ Z Z' t ω) := by
    refine HasItoDifferential.ae_forall_eq_geometric (ξ := fun _ ↦ f₀) hBc hHDmul
      (ae_of_all _ fun ω ↦ ?_)
    change F (min 0 (exitCap T F (Set.Ioi 0) ω)) ω = f₀
    rw [min_eq_left (zero_le (a := exitCap T F (Set.Ioi 0) ω)), hF0 ω]
  -- the exit time is the whole horizon: the Black-Scholes path never reaches zero
  have hτT : ∀ᵐ ω ∂μ, exitCap T F (Set.Ioi 0) ω = T := by
    filter_upwards [hGbmStop] with ω h1
    rcases lt_or_eq_of_le (hτle ω) with hc | hc
    · exfalso
      have h0 := h1 T le_rfl
      rw [min_eq_right (hτle ω), hFτ0 ω hc] at h0
      have hpos : (0:ℝ) < f₀ * Real.exp ((0 - 1 / 2 * ∑ _j : Unit, α ^ 2) * T
          + ∑ _j : Unit, α * correlatedNoise ρ Z Z' T ω) := by positivity
      exact absurd h0 hpos.ne
    · exact hc
  have hXglob : ∀ᵐ ω ∂μ, ∀ t ≤ T, F t ω
      = f₀ + driftPath (fun s ω ↦ (0:ℝ) * F s ω) t ω
        + localItoMod ((IsBrownianFamily.singleton hW).filtered ()) hPSI t ω := by
    filter_upwards [hFeq, hCongr, hτT, hGbmStop] with ω h1 h2 hτω hG
    intro t ht
    have hpos : ∀ s < t, 0 < F s ω := fun s hs ↦ by
      have hm : min s (exitCap T F (Set.Ioi 0) ω) = s := by
        rw [hτω]
        exact min_eq_left (hs.le.trans ht)
      rw [← hm, hG s (hs.le.trans ht)]
      positivity
    rw [h1 t ht hpos, ← h2 t ht]
    simp only [driftPath, zero_mul, setIntegral_const, smul_zero, add_zero]
  have hHDglob : HasItoDifferential hBfam T F (fun s ω ↦ (0:ℝ) * F s ω)
      (fun (_ : Unit) s ω ↦ α * F s ω) := by
    refine HasItoDifferential.of_eq (measurable_const (a := f₀))
      ((PredictableMemLp.const 0).congr
        (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ (zero_mul _).symm))
      (fun _ ↦ hPSI) (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) ?_
    filter_upwards [hXglob] with ω h1 t ht
    rw [h1 t ht, Fintype.sum_unique]
  filter_upwards [HasItoDifferential.ae_forall_eq_geometric (ξ := fun _ ↦ f₀) hBc hHDglob
    (ae_of_all _ fun ω ↦ hF0 ω), hW0] with ω h1 h2 t ht
  rw [h1 t ht, bsForward_eq_geometric h2]

end MathFinLib.SABR

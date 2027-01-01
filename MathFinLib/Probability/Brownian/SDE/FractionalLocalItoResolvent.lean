/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalStochasticResolvent
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula

/-!
# Fractional resolvent recovery for local Itô versions

A jointly measurable version of the fractional stochastic convolution at its varying local
horizons can be resolved pointwise in the sample coordinate at any fixed terminal time. This uses
zero extension to compare the original local Itô terms with the fractions in one predictable
`L²` space, then stochastic Fubini. Continuity
of both sides then gives the identity on one event for all horizons, for continuous versions.

## Main results

* `ae_integral_fractionalResolvent_eq_ito_of_localIto`: applying the resolvent to the supplied
  versions at their local horizons recovers the unweighted Itô integral almost surely.
* `ae_forall_integral_fractionalResolvent_eq_localItoMod`: for a continuous version, the same
  identity on one event for all times up to `T`.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Lemma 2.6.

## Tags

stochastic convolution, local Itô integral, fractional resolvent, stochastic Fubini, MSC 60H05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Set Filter LocalIto
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {g : ℝ≥0 × Ω → ℝ} {M : ℝ≥0} {α : ℝ}

private theorem localItoMod_ae_eq_ito_volterraLoading (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M) (u : ℝ≥0)
    (hP : PathwiseSquareIntegrable ℱ (T - u) fun s ω ↦ fractionalKernel α (T - u - s) * g (s, ω)) :
    localItoMod hB hP (T - u) =ᵐ[μ]
      ItoIntegralCovariation.itoIsometry hB T
        (volterraLoading (isVolterraKernel_fractionalKernel hα hα₁.le)
          (fractionalKernel_zero_of_lt_one hα₁) hg hM u) := by
  let s := T - u
  have hs : s ≤ T := tsub_le_self
  let hK := isVolterraKernel_fractionalKernel hα hα₁.le
  have h₀ := fractionalKernel_zero_of_lt_one hα₁
  let φ := volterraLoading hK h₀ hg hM u
  let ψ := restrictKernel hs φ
  let F (z : ℝ≥0 × Ω) := fractionalKernel α (s - z.1) * g z
  have hφ : ⇑φ =ᵐ[trimMeasureT (μ := μ) T ℱ] F := coeFn_volterraLoading hK h₀ hg hM u
  have hψ : ⇑ψ =ᵐ[trimMeasureT (μ := μ) s ℱ] F :=
    (coeFn_restrictKernel hs φ).trans (hφ.filter_mono (ae_mono (trimMeasureT_mono hs)))
  have hF : MemLp F 2 (trimMeasureT (μ := μ) s ℱ) := (memLp_congr_ae hψ).1 (Lp.memLp ψ)
  have hto : hF.toLp F = ψ := Lp.ext (hF.coeFn_toLp.trans hψ.symm)
  have hExt : extendKernel hs ψ = φ := by
    apply Lp.ext
    filter_upwards [coeFn_extendKernel hs ψ, indicator_ae_congr hs hψ, hφ,
      ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ] with z he hz hf hT
    rw [he, hz, hf]
    by_cases hu : z.1 ≤ s
    · have hz' : z ∈ band0 s := ⟨⟨hT.1, hu⟩, mem_univ _⟩
      exact indicator_of_mem hz' _
    · have hz' : z ∉ band0 s := fun hb ↦ hu hb.1.2
      rw [indicator_of_notMem hz']
      change 0 = fractionalKernel α (s - z.1) * g z
      rw [tsub_eq_zero_of_le (le_of_not_ge hu), h₀, zero_mul]
  have hlocal := localItoMod_ae_eq_itoProcessCLM hB hBc hP hF le_rfl
  change localItoMod hB hP s =ᵐ[μ] itoProcessCLM hB s s (hF.toLp F) at hlocal
  rw [itoProcessCLM_terminal_eq, hto, itoIntegralCLM_extend hB hs ψ,
    extendCLM_apply, hExt] at hlocal
  exact hlocal

/-- At time `T`, the path integral of a jointly measurable fractional stochastic convolution
against the first-kind resolvent recovers the unweighted Itô integral. Each supplied slice
`X t` need only agree almost surely with its own local convolution, not simultaneously in time.
The square moment assumption is on the original loading. -/
theorem ae_integral_fractionalResolvent_eq_ito_of_localIto (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M)
    {X : ℝ≥0 → Ω → ℝ} (hXm : Measurable (Function.uncurry X))
    (hP : ∀ t ≤ T, PathwiseSquareIntegrable ℱ t fun s ω ↦ fractionalKernel α (t - s) * g (s, ω))
    (hX : ∀ t (ht : t ≤ T), X t =ᵐ[μ] localItoMod hB (hP t ht) t) :
    (fun ω ↦ ∫ u in Ioc 0 T, X (T - u) ω ∂fractionalResolventMeasure α) =ᵐ[μ]
      ItoIntegralCovariation.itoIsometry hB T
        ((memLp_loading_of_lintegral_sq_le hg hM).toLp g) := by
  let ν := (fractionalResolventMeasure α).restrict (Ioc 0 T)
  letI : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt (fractionalResolventMeasure_Icc_lt_top hα₁ T)⟩
  let I := (ItoIntegralCovariation.itoIsometry hB T).toContinuousLinearMap
  let φ := volterraLoading (isVolterraKernel_fractionalKernel hα hα₁.le)
    (fractionalKernel_zero_of_lt_one hα₁) hg hM
  let χ (u : ℝ≥0) := I (φ u)
  let F (u : ℝ≥0) (ω : Ω) := X (T - u) ω
  have hχ : Integrable χ ν :=
    I.integrable_comp (integrableOn_volterraLoading_fractionalKernel hα hα₁ hg hM)
  have hFm : Measurable (Function.uncurry F) :=
    hXm.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hrep : ∀ᵐ u ∂ν, ⇑(χ u) =ᵐ[μ] F u := ae_of_all _ fun u ↦
    ((hX (T - u) tsub_le_self).trans
      (localItoMod_ae_eq_ito_volterraLoading hB hBc hα hα₁ hg hM u (hP (T - u) tsub_le_self))).symm
  have hj := StochasticFubini.jointIntegrable_of_integrable_lp χ hχ F hFm.aestronglyMeasurable hrep
  have hcoe := StochasticFubini.coeFn_integral_ae_eq χ hχ F hj hrep
  have he : (∫ u, χ u ∂ν) = I ((memLp_loading_of_lintegral_sq_le hg hM).toLp g) :=
    integral_ito_fractionalKernel_resolvent_of_lintegral_sq_le hB hα hα₁ hg hM
  rw [he] at hcoe
  exact hcoe.symm

/-- The resolvent identity for the stochastic convolution, simultaneously in time. Let `X` have
continuous paths and agree, at each time `t ≤ T`, almost surely with the local Itô integral of
`K_α (t - ·) g`. Then almost surely, for every `t ≤ T`, the resolvent applied to `X` is the local
Itô integral of `g`. -/
theorem ae_forall_integral_fractionalResolvent_eq_localItoMod (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M)
    {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hg' : PathwiseSquareIntegrable ℱ T fun s ω ↦ g (s, ω))
    (hP : ∀ t ≤ T, PathwiseSquareIntegrable ℱ t fun s ω ↦ fractionalKernel α (t - s) * g (s, ω))
    (hX : ∀ t (ht : t ≤ T), X t =ᵐ[μ] localItoMod hB (hP t ht) t) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      (∫ u in Ioc 0 t, X (t - u) ω ∂fractionalResolventMeasure α) = localItoMod hB hg' t ω := by
  have hJ : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc hXm
  have hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0 := by
    filter_upwards [hX 0 zero_le, localItoMod_zero_ae hB hBc (hP 0 zero_le)] with ω h1 h2
    exact h1.trans h2
  have hfix (t : ℝ≥0) (ht : t ≤ T) :
      (fun ω ↦ ∫ u in Ioc 0 t, X (t - u) ω ∂fractionalResolventMeasure α) =ᵐ[μ]
        localItoMod hB hg' t := by
    have hM' : ∀ s ∈ Ioc 0 t, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M := fun s hs ↦
      hM s (Ioc_subset_Ioc_right ht hs)
    have h1 := ae_integral_fractionalResolvent_eq_ito_of_localIto hB hBc hα hα₁ hg hM' hJ
      (fun s hs ↦ hP s (hs.trans ht)) (fun s hs ↦ hX s (hs.trans ht))
    have h2 := localItoMod_ae_eq_itoProcessCLM hB hBc (hg'.mono_horizon ht)
      (memLp_loading_of_lintegral_sq_le hg hM') le_rfl
    rw [itoProcessCLM_terminal_eq] at h2
    filter_upwards [h1, h2, localItoMod_eq_of_le_horizon hB hBc (hg'.mono_horizon ht) hg' ht]
      with ω e1 e2 e3
    exact e1.trans (e2.symm.trans (e3 t le_rfl))
  refine ae_forall_eq_of_continuousOn T ?_ (localItoMod_continuousOn hB hBc hg') hfix
  filter_upwards [hX0] with ω h0
  have : IsFiniteMeasure ((fractionalResolventMeasure α).restrict (Ioc 0 T)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt (fractionalResolventMeasure_Icc_lt_top hα₁ T)⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hXc ω).continuousOn
  have hcont : ContinuousOn
      (fun t ↦ ∫ u in Ioc 0 T, X (t - u) ω ∂fractionalResolventMeasure α) (Icc 0 T) :=
    continuousOn_of_dominated
      (fun t _ ↦ ((hXc ω).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun t ht ↦ ae_of_all _ fun u ↦ hC _ ⟨zero_le, tsub_le_self.trans ht.2⟩)
      (integrable_const C)
      (ae_of_all _ fun u ↦ ((hXc ω).comp (continuous_id.sub continuous_const)).continuousOn)
  refine hcont.congr fun t ht ↦ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_right ht.2) fun u hu ↦ ?_).symm
  have htu : t ≤ u := le_of_not_ge fun h ↦ hu.2 ⟨hu.1.1, h⟩
  rw [tsub_eq_zero_of_le htu, h0]

end MathFinLib.FilteredIto

/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalDeconvolution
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

* `pathwiseSquareIntegrable_fractionalKernel_mul`: the kernel times a predictable process dominated
  by a continuous one is pathwise square integrable, for `α > 1/2`.
* `ae_integral_fractionalResolvent_eq_ito_of_localIto`: applying the resolvent to the supplied
  versions at their local horizons recovers the unweighted Itô integral almost surely.
* `ae_forall_integral_fractionalResolvent_eq_localItoMod`: for a continuous version, the same
  identity on one event for all times up to `T`.
* `ae_eq_localItoMod_of_integral_fractionalResolvent`: the converse, which recovers the
  stochastic convolution equation from the resolved identity.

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
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurePreserving_sub_left_timeMeasure)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {g : ℝ≥0 × Ω → ℝ} {M : ℝ≥0} {α : ℝ}

/-- For `α > 1/2`, the fractional kernel times a predictable process dominated by a process with
continuous paths is pathwise square integrable. -/
theorem pathwiseSquareIntegrable_fractionalKernel_mul (hα : 1 / 2 < α) (t : ℝ≥0)
    {f Y : ℝ≥0 → Ω → ℝ} (hf : StronglyMeasurable[ℱ.predictable] (Function.uncurry f))
    (hY : ∀ ω, Continuous fun s ↦ Y s ω) (hfY : ∀ ω s, |f s ω| ≤ |Y s ω|) :
    PathwiseSquareIntegrable ℱ t fun s ω ↦ fractionalKernel α (t - s) * f s ω := by
  have hK2 : Integrable (fun s ↦ fractionalKernel α (t - s) ^ 2) (timeMeasureT t) := by
    have h := integrableOn_sq_rpow_kernel (H := α - 1 / 2) (by linarith only [hα])
      (Real.Gamma α)⁻¹ t
    have he : (fun s : ℝ≥0 ↦ ((Real.Gamma α)⁻¹ * (s : ℝ) ^ (α - 1 / 2 - 1 / 2)) ^ 2) =
        fun s ↦ fractionalKernel α s ^ 2 := by
      funext s
      rw [fractionalKernel, inv_mul_eq_div, show α - 1 / 2 - 1 / 2 = α - 1 by ring]
    rw [he] at h
    exact (measurePreserving_sub_left_timeMeasure t).integrable_comp_of_integrable h
  refine ⟨?_, fun ω ↦ ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hk : Measurable fun p : ℝ≥0 × Ω ↦ fractionalKernel α (t - p.1) :=
      ((measurable_fractionalKernel α).comp (measurable_const.sub measurable_id)).comp
        (WienerIntegralIto.measurable_fst_predictable ℱ)
    exact hk.stronglyMeasurable.mul hf
  · obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      ((hY ω).pow 2).continuousOn
    have hfm : Measurable fun s ↦ f s ω := by
      have h : Measurable[ℱ.predictable] (Function.uncurry f) := hf.measurable
      exact (h.mono ℱ.predictable_le_prod le_rfl).comp (measurable_id.prodMk measurable_const)
    simp only [mul_pow]
    refine hK2.mul_bdd (c := N) (hfm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.2 (hfY ω s)).trans ((le_abs_self _).trans (hN s (Ioc_subset_Icc_self hs)))

/-- The local Itô integral at the horizon `T - u` is the Itô integral on `[0, T]` of the
weighted loading with cutoff `T - u`. -/
theorem localItoMod_ae_eq_ito_volterraLoading (hB : IsFilteredPreBrownian B ℱ μ)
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
  let : IsFiniteMeasure ν := ⟨by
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

/-- The resolvent identity for the stochastic convolution, simultaneously in time. Let
`1/2 < α < 1`, let `g` be predictable with bounded second moments on `(0, T]`, and let `X` have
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

/-- A continuous process with `∫⁻ ‖X t‖⁴` bounded on `[0, t₀]` is continuous in `L²` there. -/
private theorem continuous_toLp_of_lintegral_four_le {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hXc : ∀ ω, Continuous fun t ↦ X t ω) {t₀ : ℝ≥0} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (h4 : ∀ t ≤ t₀, ∫⁻ ω, ‖X t ω‖ₑ ^ (4 : ℝ) ∂μ ≤ C)
    (h2 : ∀ u : ℝ≥0, MemLp (X (min u t₀)) 2 μ) :
    Continuous fun u ↦ (h2 u).toLp (X (min u t₀)) := by
  let Y (u : ℝ≥0) (ω : Ω) := X (min u t₀) ω
  have hYc (ω : Ω) : Continuous fun u ↦ Y u ω := (hXc ω).comp (continuous_id.min continuous_const)
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  have hd (u : ℝ≥0) : Measurable fun ω ↦ ‖Y u ω - Y a ω‖ₑ :=
    ((hXm (min u t₀)).sub (hXm (min a t₀))).eNorm
  have hsq : Tendsto (fun u ↦ ∫⁻ ω, ‖Y u ω - Y a ω‖ₑ ^ 2 ∂μ) (𝓝 a) (𝓝 0) := by
    let K : ℝ≥0∞ := 2 ^ ((4 : ℝ) - 1) * (C + C)
    have hK : K ≠ ∞ := by
      refine ENNReal.mul_ne_top ?_ (ENNReal.add_ne_top.2 ⟨hC, hC⟩)
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top
    have hfour (u : ℝ≥0) : ∫⁻ ω, ‖Y u ω - Y a ω‖ₑ ^ (4 : ℝ) ∂μ ≤ K := by
      have hp (ω : Ω) : ‖Y u ω - Y a ω‖ₑ ^ (4 : ℝ) ≤
          2 ^ ((4 : ℝ) - 1) * (‖Y u ω‖ₑ ^ (4 : ℝ) + ‖Y a ω‖ₑ ^ (4 : ℝ)) :=
        (ENNReal.rpow_le_rpow eNorm_sub_le (by norm_num)).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num))
      refine (lintegral_mono hp).trans ?_
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        ENNReal.ofNat_ne_top), lintegral_add_left ((hXm _).eNorm.pow_const _)]
      exact mul_le_mul' le_rfl (add_le_add (h4 _ (min_le_right _ _)) (h4 _ (min_le_right _ _)))
    have htr (N : ℕ) : Tendsto (fun u ↦ ∫⁻ ω, min (‖Y u ω - Y a ω‖ₑ ^ 2) N ∂μ) (𝓝 a) (𝓝 0) := by
      have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 a)
        (F := fun u ω ↦ min (‖Y u ω - Y a ω‖ₑ ^ 2) (N : ℝ≥0∞)) (f := fun _ ↦ 0)
        (fun _ ↦ (N : ℝ≥0∞))
        (Eventually.of_forall fun u ↦ ((hd u).pow_const 2).min measurable_const)
        (Eventually.of_forall fun u ↦ ae_of_all _ fun ω ↦ min_le_right _ _)
        (by simp) (ae_of_all _ fun ω ↦ by
          have hc : Continuous fun u ↦ min (‖Y u ω - Y a ω‖ₑ ^ 2) (N : ℝ≥0∞) :=
            ((ENNReal.continuous_pow 2).comp ((hYc ω).sub continuous_const).eNorm).min
              continuous_const
          simpa using hc.tendsto a)
      simpa using h
    have hsplit (N : ℕ) (hN : 0 < N) (u : ℝ≥0) :
        ∫⁻ ω, ‖Y u ω - Y a ω‖ₑ ^ 2 ∂μ ≤
          (∫⁻ ω, min (‖Y u ω - Y a ω‖ₑ ^ 2) N ∂μ) + K / N := by
      have hp (ω : Ω) : ‖Y u ω - Y a ω‖ₑ ^ 2 ≤
          min (‖Y u ω - Y a ω‖ₑ ^ 2) N + ‖Y u ω - Y a ω‖ₑ ^ (4 : ℝ) / N := by
        set d := ‖Y u ω - Y a ω‖ₑ
        rcases le_total (d ^ 2) (N : ℝ≥0∞) with h | h
        · rw [min_eq_left h]
          exact le_self_add
        · refine le_add_left ((ENNReal.le_div_iff_mul_le
            (Or.inl (Nat.cast_ne_zero.2 hN.ne')) (Or.inl (ENNReal.natCast_ne_top N))).2 ?_)
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            show d ^ 4 = d ^ 2 * d ^ 2 by ring]
          exact mul_le_mul' le_rfl h
      refine (lintegral_mono hp).trans ?_
      rw [lintegral_add_left (((hd u).pow_const 2).min measurable_const)]
      refine add_le_add le_rfl ?_
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ ((hd u).pow_const _)]
      exact mul_le_mul' (hfour u) le_rfl
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
    obtain ⟨N, hN⟩ : ∃ N : ℕ, K / N < ε / 2 := by
      have h := ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (Or.inr hK)
      rw [ENNReal.div_top] at h
      exact (h.eventually_lt_const (pos_iff_ne_zero.2 hε2)).exists
    have hN0 : 0 < N + 1 := N.succ_pos
    have hN' : K / ((N + 1 : ℕ) : ℝ≥0∞) < ε / 2 :=
      (ENNReal.div_le_div_left (Nat.cast_le.2 N.le_succ) K).trans_lt hN
    filter_upwards [(htr (N + 1)).eventually_lt_const (pos_iff_ne_zero.2 hε2)] with u hu
    exact (hsplit (N + 1) hN0 u).trans ((add_le_add hu.le hN'.le).trans (ENNReal.add_halves ε).le)
  refine tendsto_iff_edist_tendsto_0.2 ?_
  have he (u : ℝ≥0) : edist ((h2 u).toLp _) ((h2 a).toLp _) =
      (∫⁻ ω, ‖Y u ω - Y a ω‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [Lp.edist_toLp_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (((hXm _).sub (hXm _)).aestronglyMeasurable)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rfl
  simp only [he]
  have h := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 : ℝ≥0∞)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  exact h.comp hsq

/-- **The converse of the resolvent identity.** Let `1/2 < α < 1`, let `g` be predictable with
bounded second moments on `(0, T]`, and let `X` have continuous paths, vanish at time zero and have
bounded fourth moments on `[0, T]`. If for every `t ≤ T` the resolvent applied to `X` is almost
surely the Itô integral of `g`, then for every `t ≤ T`, almost surely, `X t` is the local Itô
integral of `K_α (t - ·) g`. -/
theorem ae_eq_localItoMod_of_integral_fractionalResolvent (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hα : 1 / 2 < α) (hα₁ : α < 1)
    (hg : Measurable[ℱ.predictable] g)
    (hM : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖g (s, ω)‖ₑ ^ 2 ∂μ ≤ M)
    {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hX0 : X 0 =ᵐ[μ] 0) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h4 : ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ (4 : ℝ) ∂μ ≤ C)
    (hg' : PathwiseSquareIntegrable ℱ T fun s ω ↦ g (s, ω))
    (hP : ∀ t ≤ T, PathwiseSquareIntegrable ℱ t fun s ω ↦ fractionalKernel α (t - s) * g (s, ω))
    (hres : ∀ t ≤ T,
      (fun ω ↦ ∫ u in Ioc 0 t, X (t - u) ω ∂fractionalResolventMeasure α) =ᵐ[μ]
        localItoMod hB hg' t) :
    ∀ t (ht : t ≤ T), X t =ᵐ[μ] localItoMod hB (hP t ht) t := by
  intro t₀ ht₀
  have hα0 : 0 < α := one_half_pos.trans hα
  have hJ : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hXc hXm
  have h2 (u : ℝ≥0) : MemLp (X (min u t₀)) 2 μ := by
    refine MemLp.mono_exponent (p := 2) (q := 4) ?_ (by norm_num)
    change eLpNorm _ _ _ < _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hXm _).aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ne_top_of_le_ne_top hC (h4 _ ((min_le_right _ _).trans ht₀)))
  let Xc (u : ℝ≥0) : Lp ℝ 2 μ := (h2 u).toLp (X (min u t₀))
  have hXae (u : ℝ≥0) (hu : u ≤ t₀) : ⇑(Xc u) =ᵐ[μ] X u :=
    (h2 u).coeFn_toLp.trans (Eventually.of_forall fun ω ↦ by rw [min_eq_left hu])
  have hXcc : Continuous Xc :=
    continuous_toLp_of_lintegral_four_le hXm hXc hC (fun t ht ↦ h4 t (ht.trans ht₀)) h2
  let hK := isVolterraKernel_fractionalKernel hα hα₁.le
  have h₀ := fractionalKernel_zero_of_lt_one hα₁
  have hMt (s : ℝ≥0) (hs : s ≤ T) : ∀ r ∈ Ioc 0 s, ∫⁻ ω, ‖g (r, ω)‖ₑ ^ 2 ∂μ ≤ M := fun r hr ↦
    hM r (Ioc_subset_Ioc_right hs hr)
  -- the stochastic convolution in `L²`, on the horizon `t₀`
  let I (u : ℝ≥0) : Lp ℝ 2 μ := ItoIntegralCovariation.itoIsometry hB t₀
    (volterraLoading hK h₀ hg (hMt t₀ ht₀) (t₀ - u))
  have hIc : Continuous I :=
    (ItoIntegralCovariation.itoIsometry hB t₀).continuous.comp
      ((continuous_volterraLoading hK h₀ hg (hMt t₀ ht₀)).comp
        (continuous_const.sub continuous_id))
  have hI (u : ℝ≥0) (hu : u ≤ t₀) : ⇑(I u) =ᵐ[μ] localItoMod hB (hP u (hu.trans ht₀)) u := by
    have key (v : ℝ≥0) (hv : t₀ - v = u)
        (hPv : PathwiseSquareIntegrable ℱ (t₀ - v)
          fun s ω ↦ fractionalKernel α (t₀ - v - s) * g (s, ω)) :
        localItoMod hB hPv (t₀ - v) =ᵐ[μ] ItoIntegralCovariation.itoIsometry hB t₀
          (volterraLoading hK h₀ hg (hMt t₀ ht₀) v) :=
      localItoMod_ae_eq_ito_volterraLoading hB hBc hα hα₁ hg (hMt t₀ ht₀) v hPv
    have hv := tsub_tsub_cancel_of_le hu
    have hPv : PathwiseSquareIntegrable ℱ (t₀ - (t₀ - u))
        fun s ω ↦ fractionalKernel α (t₀ - (t₀ - u) - s) * g (s, ω) := by
      rw [hv]
      exact hP u (hu.trans ht₀)
    have h := key (t₀ - u) hv hPv
    have e : ∀ (a : ℝ≥0) (ha : a = u)
        (h₁ : PathwiseSquareIntegrable ℱ a fun s ω ↦ fractionalKernel α (a - s) * g (s, ω)),
        localItoMod hB h₁ a = localItoMod hB (hP u (hu.trans ht₀)) u := by
      intro a ha h₁
      subst ha
      rfl
    rw [e _ hv hPv] at h
    exact h.symm
  let R (u : ℝ≥0) : Lp ℝ 2 μ := Xc u - I u
  have hRc : Continuous R := hXcc.sub hIc
  -- the resolvent annihilates the difference
  have hzero (r : ℝ≥0) (hr : r ≤ t₀) :
      (∫ u in Ioc 0 r, R (r - u) ∂fractionalResolventMeasure α) = 0 := by
    let ν := (fractionalResolventMeasure α).restrict (Ioc 0 r)
    have : IsFiniteMeasure ν := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Ioc_subset_Icc_self).trans_lt
        (fractionalResolventMeasure_Icc_lt_top hα₁ r)⟩
    have hint {Φ : ℝ≥0 → Lp ℝ 2 μ} (hΦ : Continuous Φ) : Integrable (fun u ↦ Φ (r - u)) ν := by
      obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).exists_bound_of_continuousOn
        hΦ.continuousOn
      exact .of_bound (hΦ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable N
        (ae_of_all _ fun u ↦ hN _ ⟨zero_le, tsub_le_self⟩)
    have hrT := hr.trans ht₀
    let J := (ItoIntegralCovariation.itoIsometry hB r).toContinuousLinearMap
    let G := J ((memLp_loading_of_lintegral_sq_le hg (hMt r hrT)).toLp g)
    -- the convolution part
    have hIint : (∫ u, I (r - u) ∂ν) = G := by
      have he : (fun u ↦ I (r - u)) =ᵐ[ν]
          fun u ↦ J (volterraLoading hK h₀ hg (hMt r hrT) u) := by
        refine ae_of_all _ fun u ↦ Lp.ext ?_
        have hru : r - u ≤ r := tsub_le_self
        have hP' : PathwiseSquareIntegrable ℱ (r - u)
            fun s ω ↦ fractionalKernel α (r - u - s) * g (s, ω) := hP _ (hru.trans hrT)
        exact (hI _ (hru.trans hr)).trans
          (localItoMod_ae_eq_ito_volterraLoading hB hBc hα hα₁ hg (hMt r hrT) u hP')
      rw [integral_congr_ae he]
      exact integral_ito_fractionalKernel_resolvent_of_lintegral_sq_le hB hα hα₁ hg (hMt r hrT)
    -- the process part
    have hXint : (∫ u, Xc (r - u) ∂ν) = G := by
      let F (u : ℝ≥0) (ω : Ω) := X (r - u) ω
      have hχ := hint hXcc
      have hFm : Measurable (Function.uncurry F) :=
        hJ.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
      have hrep : ∀ᵐ u ∂ν, ⇑(Xc (r - u)) =ᵐ[μ] F u := ae_of_all _ fun u ↦
        hXae _ (tsub_le_self.trans hr)
      have hj := StochasticFubini.jointIntegrable_of_integrable_lp _ hχ F
        hFm.aestronglyMeasurable hrep
      have hcoe := StochasticFubini.coeFn_integral_ae_eq _ hχ F hj hrep
      have h₁ := localItoMod_ae_eq_itoProcessCLM hB hBc (hg'.mono_horizon hrT)
        (memLp_loading_of_lintegral_sq_le hg (hMt r hrT)) le_rfl
      rw [itoProcessCLM_terminal_eq] at h₁
      refine Lp.ext (hcoe.trans ((hres r hrT).trans ?_))
      filter_upwards [h₁, localItoMod_eq_of_le_horizon hB hBc (hg'.mono_horizon hrT) hg' hrT]
        with ω e1 e2
      exact (e2 r le_rfl).symm.trans e1
    change (∫ u, Xc (r - u) - I (r - u) ∂ν) = 0
    rw [integral_sub (hint hXcc) (hint hIc), hXint, hIint, sub_self]
  -- hence its time integrals vanish, and so does it
  have hR0 : R t₀ = 0 := by
    rcases eq_or_ne t₀ 0 with h0 | h0
    · have hX' : ⇑(Xc t₀) =ᵐ[μ] 0 := (hXae t₀ le_rfl).trans (by rw [h0]; exact hX0)
      have hI' : ⇑(I t₀) =ᵐ[μ] 0 := by
        have e : ∀ (a : ℝ≥0) (ha : a ≤ T), a = 0 → localItoMod hB (hP a ha) a =ᵐ[μ] 0 := by
          intro a ha h
          subst h
          exact localItoMod_zero_ae hB hBc (hP 0 ha)
        exact (hI t₀ le_rfl).trans (e t₀ ht₀ h0)
      change Xc t₀ - I t₀ = 0
      rw [sub_eq_zero]
      exact Lp.ext (hX'.trans hI'.symm)
    have ht₀0 : 0 < t₀ := pos_iff_ne_zero.2 h0
    let f (u : ℝ≥0) : ℝ := inner ℝ (R t₀) (R (min u t₀))
    have hfc : Continuous f :=
      continuous_const.inner (hRc.comp (continuous_id.min continuous_const))
    obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t₀)).exists_bound_of_continuousOn
      hfc.continuousOn
    have hfN (u : ℝ≥0) : |f u| ≤ N := by
      have h := hN (min u t₀) ⟨zero_le, min_le_right _ _⟩
      simpa only [f, Real.norm_eq_abs, min_eq_left (min_le_right u t₀)] using h
    have hF (h : ℝ≥0) (hh : h ≤ t₀) : (∫ s in Ioc 0 h, f s ∂timeMeasure) = 0 := by
      rw [← integral_fractionalKernel_mul_resolvent_convolution hα0 hα₁ hfc.measurable hfN h]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hs' : s ≤ t₀ := hs.2.trans hh
      have : IsFiniteMeasure ((fractionalResolventMeasure α).restrict (Ioc 0 s)) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono Ioc_subset_Icc_self).trans_lt
          (fractionalResolventMeasure_Icc_lt_top hα₁ s)⟩
      have hint : Integrable (fun u ↦ R (s - u))
          ((fractionalResolventMeasure α).restrict (Ioc 0 s)) := by
        obtain ⟨N', hN'⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_bound_of_continuousOn
          hRc.continuousOn
        exact .of_bound (hRc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable N'
          (ae_of_all _ fun u ↦ hN' _ ⟨zero_le, tsub_le_self⟩)
      have he : (∫ u in Ioc 0 s, f (s - u) ∂fractionalResolventMeasure α) = 0 := by
        have h₁ : (fun u ↦ f (s - u)) = fun u ↦ inner ℝ (R t₀) (R (s - u)) := by
          funext u
          simp only [f, min_eq_left (tsub_le_self.trans hs' : s - u ≤ t₀)]
        rw [h₁, integral_inner hint, hzero s hs', inner_zero_right]
      rw [he, mul_zero]
    by_contra hne
    have hpos : 0 < f t₀ := by
      simp only [f, min_self]
      exact real_inner_self_pos.2 hne
    obtain ⟨a, hat, hsub⟩ := exists_Ioc_subset_of_mem_nhds
      ((isOpen_lt continuous_const hfc).mem_nhds hpos) ⟨0, ht₀0⟩
    have hfi (r : ℝ≥0) : IntegrableOn f (Ioc 0 r) timeMeasure :=
      (hfc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hsplit : (∫ s in Ioc 0 t₀, f s ∂timeMeasure) =
        (∫ s in Ioc 0 a, f s ∂timeMeasure) + ∫ s in Ioc a t₀, f s ∂timeMeasure := by
      rw [← Ioc_union_Ioc_eq_Ioc zero_le hat.le,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hfi a)
          ((hfi t₀).mono_set (Ioc_subset_Ioc_left zero_le))]
    have hp : 0 < ∫ s in Ioc a t₀, f s ∂timeMeasure := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun w hw ↦ (hsub hw).le)
        ((hfi t₀).mono_set (Ioc_subset_Ioc_left zero_le))]
      refine lt_of_lt_of_le ?_ (measure_mono fun w (hw : w ∈ Ioc a t₀) ↦
        ⟨(hsub hw).ne', hw⟩)
      rw [show timeMeasure (Ioc a t₀) = ENNReal.ofReal ((t₀ : ℝ) - a) from
        ItoIntegralL2.timeMeasure_Ioc a t₀]
      exact ENNReal.ofReal_pos.2 (sub_pos.2 (NNReal.coe_lt_coe.2 hat))
    rw [hF t₀ le_rfl, hF a hat.le, zero_add] at hsplit
    exact hp.ne hsplit
  have hXI : Xc t₀ = I t₀ := sub_eq_zero.1 hR0
  refine (hXae t₀ le_rfl).symm.trans ?_
  rw [hXI]
  exact hI t₀ le_rfl

end MathFinLib.FilteredIto

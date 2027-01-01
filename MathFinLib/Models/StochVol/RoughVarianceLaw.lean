/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.RoughHeston
public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Brownian.Ito.Filtered.EnlargedRepresentation
public import MathFinLib.Probability.Brownian.SDE.FractionalLocalItoResolvent
public import MathFinLib.Probability.Martingales.PathSpaceLimit

/-!
# The martingale problem of the rough variance

A law on `C([0, T], ℝ)` solves the martingale problem of the rough variance when its paths start at
`v₀` and stay nonnegative, their fourth moments are bounded, and the resolved process
`L * (w - w 0) - ∫ κ (θ - w)` is a local martingale with bracket `∫ ξ² w`. Here `L` is the
resolvent of the first kind of the fractional kernel. Each such law gives a weak solution of the
Volterra equation: Doob's representation gives the Brownian motion on an enlarged space, and the
converse resolvent identity gives back the equation.

## Main definitions

* `resolvedPath`, `bracketPath`, `roughVarianceLoading`: the resolved process, its bracket and its
  diffusion loading, on path space.
* `IsRoughVarianceLaw`: the martingale problem.

## Main results

* `hasMatrixBracket_resolvedPath`: the bracket follows from two martingale properties.
* `IsRoughVarianceLaw.exists_isVolterraSolution`: for `0 < H < 1/2`, a solution of the martingale
  problem gives a weak solution of the equation on `[0, T]`.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Theorem 3.4.

## Tags

rough volatility, rough Heston, stochastic Volterra equation, martingale problem, MSC 60H10,
MSC 45D05, JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurePreserving_sub_left_timeMeasure)
open MathFinLib.AdaptedDrift (driftPath)
open scoped NNReal ENNReal Topology

variable {T : ℝ≥0} {α H κ θ ξ v₀ : ℝ}

/-! ### The resolved process and its bracket -/

/-- `∫_(0,t] (w (t - u) - w 0) L(du) - ∫₀ᵗ κ (θ - w s) ds`, with `t` cut at `T` and `L` the
resolvent measure of the fractional kernel of order `α`. -/
def resolvedPath (α κ θ : ℝ) (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ :=
  (∫ u in Ioc 0 (min t T), (w (projIcc 0 T zero_le (min t T - u)) - w (projIcc 0 T zero_le 0))
      ∂fractionalResolventMeasure α)
    - ∫ s in Ioc 0 (min t T), κ * (θ - w (projIcc 0 T zero_le s)) ∂timeMeasure

/-- `∫₀ᵗ ξ² w s ds` on the positive part of the path, with `t` cut at `T`. -/
def bracketPath (ξ : ℝ) (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ :=
  ∫ s in Ioc 0 (min t T), ξ ^ 2 * max (w (projIcc 0 T zero_le s)) 0 ∂timeMeasure

/-- The loading `ξ √(w t)` on `[0, T]`, zero afterwards. -/
def roughVarianceLoading (ξ : ℝ) (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ :=
  (Iic T).indicator (fun s ↦ ξ * Real.sqrt (w (projIcc 0 T zero_le s))) t

private theorem isFiniteMeasure_resolvent_Ioc (hα₁ : α < 1) (t : ℝ≥0) :
    IsFiniteMeasure ((fractionalResolventMeasure α).restrict (Ioc 0 t)) := ⟨by
  rw [Measure.restrict_apply_univ]
  exact (measure_mono Ioc_subset_Icc_self).trans_lt (fractionalResolventMeasure_Icc_lt_top hα₁ t)⟩

private theorem isFiniteMeasure_time_Ioc (t : ℝ≥0) :
    IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) := ⟨by
  rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
  exact ENNReal.ofReal_lt_top⟩

private theorem continuous_path (w : C(Icc (0 : ℝ≥0) T, ℝ)) :
    Continuous fun s ↦ w (projIcc 0 T zero_le s) := w.continuous.comp continuous_projIcc

theorem continuous_resolvedPath (hα₁ : α < 1) (t : ℝ≥0) :
    Continuous (resolvedPath (T := T) α κ θ t) := by
  have := isFiniteMeasure_resolvent_Ioc hα₁ (min t T)
  have := isFiniteMeasure_time_Ioc (min t T)
  refine (continuous_setIntegral_Ioc_of_uncurry (fractionalResolventMeasure α) (min t T) _ ?_).sub
    (continuous_setIntegral_Ioc_of_uncurry timeMeasure (min t T) _ ?_)
  · exact (continuous_eval_projIcc.comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd))).sub
        (continuous_eval_projIcc.comp (continuous_fst.prodMk continuous_const))
  · exact continuous_const.mul (continuous_const.sub continuous_eval_projIcc)

theorem continuous_bracketPath (t : ℝ≥0) : Continuous (bracketPath (T := T) ξ t) := by
  have := isFiniteMeasure_time_Ioc (min t T)
  exact continuous_setIntegral_Ioc_of_uncurry timeMeasure (min t T) _
    (continuous_const.mul (continuous_eval_projIcc.max continuous_const))

theorem resolvedPath_min (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) :
    resolvedPath α κ θ t w = resolvedPath α κ θ (min t T) w := by
  simp only [resolvedPath, min_assoc, min_self]

theorem bracketPath_min (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) :
    bracketPath ξ t w = bracketPath ξ (min t T) w := by
  simp only [bracketPath, min_assoc, min_self]

theorem resolvedPath_zero (w : C(Icc (0 : ℝ≥0) T, ℝ)) : resolvedPath α κ θ 0 w = 0 := by
  simp only [resolvedPath, min_eq_left (zero_le (a := T)), Ioc_self, Measure.restrict_empty,
    integral_zero_measure, sub_self]

/-- The resolved process at `t` does not see the path after `t`. -/
theorem resolvedPath_stopPath {s t : ℝ≥0} (hts : t ≤ s) (w : C(Icc (0 : ℝ≥0) T, ℝ)) :
    resolvedPath α κ θ t (stopPath s w) = resolvedPath α κ θ t w := by
  have h {u : ℝ≥0} (hu : u ≤ t) :
      stopPath s w (projIcc 0 T zero_le u) = w (projIcc 0 T zero_le u) :=
    stopPath_apply_projIcc (hu.trans hts) w
  unfold resolvedPath
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    simp only [h (tsub_le_self.trans (min_le_left t T)), h zero_le]
  · refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp only [h (hu.2.trans (min_le_left t T))]

theorem bracketPath_stopPath {s t : ℝ≥0} (hts : t ≤ s) (w : C(Icc (0 : ℝ≥0) T, ℝ)) :
    bracketPath ξ t (stopPath s w) = bracketPath ξ t w := by
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  simp only [stopPath_apply_projIcc (hu.2.trans ((min_le_left t T).trans hts))]

/-- The resolved process has continuous paths. -/
theorem continuous_resolvedPath_time (hα₁ : α < 1) (w : C(Icc (0 : ℝ≥0) T, ℝ)) :
    Continuous fun t ↦ resolvedPath α κ θ t w := by
  let f (s : ℝ≥0) := w (projIcc 0 T zero_le s) - w (projIcc 0 T zero_le 0)
  have h1 : ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, f (t - u) ∂fractionalResolventMeasure α)
      (Icc 0 T) :=
    continuousOn_fractionalResolvent_path hα₁
      ((continuous_path w).sub continuous_const).continuousOn (sub_self _)
  have h2 : Continuous fun t ↦
      ∫ s in Ioc 0 t, κ * (θ - w (projIcc 0 T zero_le s)) ∂timeMeasure := by
    have hc : Continuous fun s ↦ κ * (θ - w (projIcc 0 T zero_le s)) :=
      continuous_const.mul (continuous_const.sub (continuous_path w))
    have h := Volterra.continuous_kernel_integral (k := fun _ ↦ 1) measurable_const
      (fun S ↦ by
        have := isFiniteMeasure_time_Ioc S
        exact integrable_const _) hc
    simpa only [one_mul] using h
  exact (h1.comp_continuous (continuous_id.min continuous_const)
    fun t ↦ ⟨zero_le, min_le_right _ _⟩).sub (h2.comp (continuous_id.min continuous_const))

theorem continuous_bracketPath_time (w : C(Icc (0 : ℝ≥0) T, ℝ)) :
    Continuous fun t ↦ bracketPath ξ t w := by
  have h := Volterra.continuous_kernel_integral (k := fun _ ↦ 1) measurable_const
    (fun S ↦ by
      have := isFiniteMeasure_time_Ioc S
      exact integrable_const _)
    (continuous_const.mul ((continuous_path w).max continuous_const) :
      Continuous fun s ↦ ξ ^ 2 * max (w (projIcc 0 T zero_le s)) 0)
  simp only [one_mul] at h
  exact h.comp (continuous_id.min continuous_const)

private theorem stronglyAdapted_sqrt_path (ξ : ℝ) :
    StronglyAdapted (pathFiltration T) fun t w ↦ ξ * Real.sqrt (w (projIcc 0 T zero_le t)) :=
  fun t ↦ (continuous_const.mul continuous_id.sqrt).comp_stronglyMeasurable
    (stronglyAdapted_eval_pathFiltration t)

private theorem continuous_sqrt_path (ξ : ℝ) (w : C(Icc (0 : ℝ≥0) T, ℝ)) :
    Continuous fun t ↦ ξ * Real.sqrt (w (projIcc 0 T zero_le t)) :=
  continuous_const.mul (continuous_path w).sqrt

theorem pathwiseSquareIntegrable_roughVarianceLoading (T' : ℝ≥0) :
    PathwiseSquareIntegrable (pathFiltration T) T' (roughVarianceLoading (T := T) ξ) := by
  have hY := PathwiseSquareIntegrable.ofContinuous (T := T') (stronglyAdapted_sqrt_path (T := T) ξ)
    (continuous_sqrt_path ξ)
  refine ⟨?_, fun w ↦ ?_⟩
  · let : MeasurableSpace (ℝ≥0 × C(Icc (0 : ℝ≥0) T, ℝ)) := (pathFiltration T).predictable
    have hS : MeasurableSet (Prod.fst ⁻¹' Iic T : Set (ℝ≥0 × C(Icc (0 : ℝ≥0) T, ℝ))) :=
      (WienerIntegralIto.measurable_fst_predictable (pathFiltration T)) measurableSet_Iic
    have he : Function.uncurry (roughVarianceLoading (T := T) ξ) =
        (Prod.fst ⁻¹' Iic T).indicator (Function.uncurry fun t w ↦
          ξ * Real.sqrt (w (projIcc 0 T zero_le t))) := rfl
    change StronglyMeasurable (Function.uncurry (roughVarianceLoading (T := T) ξ))
    rw [he]
    exact StronglyMeasurable.indicator hY.predictable hS
  · have he : (fun s ↦ roughVarianceLoading ξ s w ^ 2) =
        (Iic T).indicator fun s ↦ (ξ * Real.sqrt (w (projIcc 0 T zero_le s))) ^ 2 := by
      funext s
      by_cases hs : s ∈ Iic T
      · simp only [roughVarianceLoading, indicator_of_mem hs]
      · simp only [roughVarianceLoading, indicator_of_notMem hs, zero_pow two_ne_zero]
    rw [he]
    exact (hY.integrable_sq w).indicator measurableSet_Iic

/-- If the resolved process and its square minus the bracket are martingales, then the resolved
process is a continuous local martingale with loading `ξ √w`. -/
theorem hasMatrixBracket_resolvedPath (hα₁ : α < 1) {P : Measure C(Icc (0 : ℝ≥0) T, ℝ)}
    [IsFiniteMeasure P] (hM : Martingale (resolvedPath α κ θ) (pathFiltration T) P)
    (hN : Martingale (fun t w ↦ resolvedPath α κ θ t w ^ 2 - bracketPath ξ t w)
      (pathFiltration T) P) :
    HasMatrixBracket (pathFiltration T) P (fun _ : Unit ↦ resolvedPath α κ θ)
      (fun _ _ : Unit ↦ roughVarianceLoading ξ) := by
  have hbr : driftPath (fun s w ↦ ∑ _k : Unit,
      roughVarianceLoading ξ s w * roughVarianceLoading ξ s w) =
      fun t (w : C(Icc (0 : ℝ≥0) T, ℝ)) ↦ bracketPath ξ t w := by
    funext t w
    have he : (fun s ↦ ∑ _k : Unit, roughVarianceLoading ξ s w * roughVarianceLoading ξ s w) =
        (Iic T).indicator fun s ↦ ξ ^ 2 * max (w (projIcc 0 T zero_le s)) 0 := by
      funext s
      rw [Fintype.sum_unique]
      by_cases hs : s ∈ Iic T
      · simp only [roughVarianceLoading, indicator_of_mem hs]
        rw [← sq, mul_pow, Real.sq_sqrt']
      · simp only [roughVarianceLoading, indicator_of_notMem hs, mul_zero]
    rw [driftPath, he, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
    rfl
  have hc := continuous_resolvedPath_time (T := T) (κ := κ) (θ := θ) hα₁
  refine ⟨fun _ ↦ hM.stronglyAdapted, fun _ w ↦ hc w, fun _ w ↦ resolvedPath_zero w,
    fun _ ↦ Martingale.IsLocalMartingale hM fun w ↦ (hc w).isCadlag,
    fun _ _ T' ↦ pathwiseSquareIntegrable_roughVarianceLoading T', fun _ _ ↦ ?_⟩
  have he : (fun t (w : C(Icc (0 : ℝ≥0) T, ℝ)) ↦ resolvedPath α κ θ t w * resolvedPath α κ θ t w
      - driftPath (fun s w ↦ ∑ _k : Unit,
        roughVarianceLoading ξ s w * roughVarianceLoading ξ s w) t w) =
      fun t w ↦ resolvedPath α κ θ t w ^ 2 - bracketPath ξ t w := by
    funext t w
    rw [hbr, ← sq]
  rw [he]
  exact Martingale.IsLocalMartingale hN fun w ↦
    (((hc w).pow 2).sub (continuous_bracketPath_time w)).isCadlag

/-! ### Solving the equation -/

/-- A law `P` on `C([0, T], ℝ)` solves the martingale problem of the rough variance of Hurst index
`H`: its paths are nonnegative and start at `v₀`, their fourth moments are bounded, and the resolved
process is a continuous local martingale with bracket `∫ ξ² w`. -/
structure IsRoughVarianceLaw (H κ θ ξ v₀ : ℝ) (T : ℝ≥0)
    (P : Measure C(Icc (0 : ℝ≥0) T, ℝ)) : Prop where
  /-- Almost every path is nonnegative and starts at `v₀`. -/
  ae_nonneg_start : ∀ᵐ w ∂P, (∀ r, 0 ≤ w r) ∧ w (projIcc 0 T zero_le 0) = v₀
  /-- The fourth moments of the coordinates are bounded. -/
  moment : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ r, ∫⁻ w, ‖w r‖ₑ ^ (4 : ℝ) ∂P ≤ C
  /-- The resolved process has loading `ξ √w` against a Brownian motion. -/
  bracket : HasMatrixBracket (pathFiltration T) P (fun _ : Unit ↦ resolvedPath (H + 1 / 2) κ θ)
    (fun _ _ : Unit ↦ roughVarianceLoading ξ)

/-- The fourth moment of `V t - V 0` minus the convolution of the fractional kernel with the drift
`κ (θ - V)` is bounded on `[0, T]` when the fourth moments of `V` are. -/
private theorem exists_lintegral_defect_rpow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hα0 : 0 < α) (κ θ : ℝ) (T : ℝ≥0)
    {V : ℝ≥0 → Ω → ℝ} (hVc : ∀ ω, Continuous fun t ↦ V t ω) (hVm : ∀ t, Measurable (V t))
    {M4 : ℝ≥0∞} (hM4 : M4 ≠ ∞) (hVM : ∀ t, ∫⁻ ω, ‖V t ω‖ₑ ^ (4 : ℝ) ∂μ ≤ M4) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ≤ T, ∫⁻ ω, ‖V t ω - V 0 ω - ∫ s in Ioc 0 t,
      fractionalKernel α (t - s) * (κ * (θ - V s ω)) ∂timeMeasure‖ₑ ^ (4 : ℝ) ∂μ ≤ C := by
  have hKm := measurable_fractionalKernel α
  have h8 : (8 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hr4 {a : ℝ≥0∞} (ha : a ≠ ∞) : a ^ (4 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ha
  have hadd4 (a b : ℝ≥0∞) : (a + b) ^ (4 : ℝ) ≤ 8 * (a ^ (4 : ℝ) + b ^ (4 : ℝ)) := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 4) (by norm_num)
    rwa [show (2 : ℝ≥0∞) ^ ((4 : ℝ) - 1) = 8 by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num] at h
  set CG : ℝ≥0∞ := ‖κ‖ₑ ^ (4 : ℝ) * (8 * (‖θ‖ₑ ^ (4 : ℝ) + M4)) with hCG
  have hCGtop : CG ≠ ∞ := ENNReal.mul_ne_top (hr4 eNorm_ne_top)
    (ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hr4 eNorm_ne_top, hM4⟩))
  set κK : ℝ≥0∞ := ∫⁻ r in Ioc 0 T, ‖fractionalKernel α r‖ₑ ∂timeMeasure with hκK
  have hκKtop : κK ≠ ∞ := (integrableOn_fractionalKernel hα0 T).2.ne
  set CD : ℝ≥0∞ := κK ^ (4 : ℝ) * CG with hCD
  set CZ : ℝ≥0∞ := 8 * (8 * (M4 + M4) + CD) with hCZ
  have hCDtop : CD ≠ ∞ := ENNReal.mul_ne_top (hr4 hκKtop) hCGtop
  have hCZtop : CZ ≠ ∞ := ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hM4, hM4⟩), hCDtop⟩)
  refine ⟨CZ, hCZtop, fun t ht ↦ ?_⟩
  let G (s : ℝ≥0) (z : Ω) : ℝ≥0∞ := ‖κ‖ₑ * (‖θ‖ₑ + ‖V s z‖ₑ)
  have hGm : Measurable (Function.uncurry G) :=
    (measurable_const.add
      (measurable_uncurry_of_continuous_of_measurable hVc hVm).eNorm).const_mul _
  have hG4 (s : ℝ≥0) : ∫⁻ z, G s z ^ (4 : ℝ) ∂μ ≤ CG := by
    simp only [G, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
    rw [lintegral_const_mul' _ _ (hr4 eNorm_ne_top)]
    refine mul_le_mul' le_rfl ((lintegral_mono fun z ↦ hadd4 _ _).trans ?_)
    rw [lintegral_const_mul' _ _ h8, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (hVM s))
  have hw : Measurable fun s ↦ ‖fractionalKernel α (t - s)‖ₑ :=
    (hKm.comp (measurable_const.sub measurable_id)).eNorm
  have hD4 : ∫⁻ z, (∫⁻ s in Ioc 0 t, ‖fractionalKernel α (t - s)‖ₑ * G s z ∂timeMeasure)
      ^ (4 : ℝ) ∂μ ≤ CD := by
    have := isFiniteMeasure_time_Ioc t
    refine (lintegral_rpow_lintegral_mul_le hw hGm (by norm_num : (1 : ℝ) ≤ 4)
      (ae_of_all _ hG4)).trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl
    rw [(measurePreserving_sub_left_timeMeasure t).lintegral_comp hKm.eNorm]
    exact lintegral_mono_set (Ioc_subset_Ioc_right ht)
  have hpt (z : Ω) : ‖V t z - V 0 z - ∫ s in Ioc 0 t,
      fractionalKernel α (t - s) * (κ * (θ - V s z)) ∂timeMeasure‖ₑ ≤ (‖V t z‖ₑ + ‖V 0 z‖ₑ) +
      ∫⁻ s in Ioc 0 t, ‖fractionalKernel α (t - s)‖ₑ * G s z ∂timeMeasure := by
    refine eNorm_sub_le.trans (add_le_add eNorm_sub_le ?_)
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
    simp only [G, eNorm_mul]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl eNorm_sub_le)
  refine (lintegral_mono fun z ↦ (ENNReal.rpow_le_rpow (hpt z) (by norm_num)).trans
    (hadd4 _ _)).trans ?_
  have hm1 : Measurable fun z ↦ (‖V t z‖ₑ + ‖V 0 z‖ₑ) ^ (4 : ℝ) :=
    ((hVm t).eNorm.add (hVm 0).eNorm).pow_const _
  rw [lintegral_const_mul' _ _ h8, lintegral_add_left hm1]
  refine mul_le_mul' le_rfl (add_le_add ?_ hD4)
  refine (lintegral_mono fun z ↦ hadd4 _ _).trans ?_
  have hm2 : Measurable fun z ↦ ‖V t z‖ₑ ^ (4 : ℝ) := (hVm t).eNorm.pow_const _
  rw [lintegral_const_mul' _ _ h8, lintegral_add_left hm2]
  exact mul_le_mul' le_rfl (add_le_add (hVM t) (hVM 0))
/-- **From the martingale problem to the equation.** For `0 < H < 1/2`, a solution of the
martingale problem of the rough variance gives a probability space, a Brownian motion `B` and a
solution on `[0, T]` of the Volterra equation with the fractional kernel, drift `κ (θ - v)` and
diffusion `ξ √v`. Almost surely the solution is nonnegative and starts at `v₀`, and its fourth
moments are bounded. -/
theorem IsRoughVarianceLaw.exists_isVolterraSolution {P : Measure C(Icc (0 : ℝ≥0) T, ℝ)}
    [IsProbabilityMeasure P] (hP : IsRoughVarianceLaw H κ θ ξ v₀ T P) (hH : 0 < H)
    (hH₂ : H < 1 / 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Unit → ℝ≥0 → Ω → ℝ)
      (hB : IsBrownianFamily B ℱ Q) (V : ℝ≥0 → Ω → Unit → ℝ),
      (∀ j ω, Continuous fun t ↦ B j t ω) ∧
      IsVolterraSolution hB
        (convCoeff (roughVarianceKernel H) (fun _ v _ ↦ κ * (θ - v ())))
        (convCoeff (roughVarianceKernel H) (fun _ v _ _ ↦ ξ * Real.sqrt (v ())))
        T (fun _ _ _ ↦ v₀) V ∧
      (∀ᵐ ω ∂Q, (∀ t, 0 ≤ V t ω ()) ∧ V 0 ω () = v₀) ∧
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, ∫⁻ ω, ‖V t ω ()‖ₑ ^ (4 : ℝ) ∂Q ≤ C := by
  set α : ℝ := H + 1 / 2 with hαdef
  have hα : 1 / 2 < α := by rw [hαdef]; linarith only [hH]
  have hα₁ : α < 1 := by rw [hαdef]; linarith only [hH₂]
  have hα0 : 0 < α := one_half_pos.trans hα
  have hkα : roughVarianceKernel H = fractionalKernel α := rfl
  obtain ⟨M4, hM4, h4⟩ := hP.moment
  obtain ⟨Ω₁, _, P₁, _, 𝓕₁, π, hπ, -, hmeas, -, B₁, hB₁, hσ₁, hB₁c, -, hrep⟩ :=
    hP.bracket.exists_extension
  -- the solution on the extended space
  let V (t : ℝ≥0) (z : Ω₁) : ℝ := π z (projIcc 0 T zero_le t)
  have hVc (z : Ω₁) : Continuous fun t ↦ V t z := continuous_path (π z)
  have hVad : StronglyAdapted 𝓕₁ V := fun t ↦
    (stronglyAdapted_eval_pathFiltration t).comp_measurable (hmeas t)
  have hVm (t : ℝ≥0) : Measurable (V t) :=
    (continuous_eval_const (projIcc 0 T zero_le t)).measurable.comp hπ.measurable
  have hV0 : ∀ᵐ z ∂P₁, (∀ t, 0 ≤ V t z) ∧ V 0 z = v₀ :=
    (hπ.quasiMeasurePreserving.ae hP.ae_nonneg_start).mono fun z h ↦ ⟨fun t ↦ h.1 _, h.2⟩
  have hVM (t : ℝ≥0) : ∫⁻ z, ‖V t z‖ₑ ^ (4 : ℝ) ∂P₁ ≤ M4 := by
    have hm : Measurable fun w : C(Icc (0 : ℝ≥0) T, ℝ) ↦
        ‖w (projIcc 0 T zero_le t)‖ₑ ^ (4 : ℝ) :=
      ((continuous_eval_const _).measurable.eNorm).pow_const _
    rw [hπ.lintegral_comp hm]
    exact h4 _
  -- the stochastic convolution equation
  set L := fractionalResolventMeasure α with hL
  have hKm := measurable_fractionalKernel α
  let Y (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ := ξ * Real.sqrt (w (projIcc 0 T zero_le t))
  have hYc (w : C(Icc (0 : ℝ≥0) T, ℝ)) : Continuous fun t ↦ Y t w := continuous_sqrt_path ξ w
  have hYp : StronglyMeasurable[𝓕₁.predictable] (Function.uncurry fun s z ↦ Y s (π z)) := by
    have had : StronglyAdapted 𝓕₁ fun s z ↦ Y s (π z) := fun t ↦
      (continuous_const.mul continuous_id.sqrt).comp_stronglyMeasurable (hVad t)
    exact had.isStronglyPredictable_of_leftContinuous fun z _ ↦
      (hYc (π z)).continuousWithinAt
  let gm (p : ℝ≥0 × Ω₁) : ℝ := roughVarianceLoading ξ p.1 (π p.2)
  have hg'p : PathwiseSquareIntegrable 𝓕₁ T fun s z ↦ gm (s, z) := hσ₁ () () T
  have hgm : Measurable[𝓕₁.predictable] gm := hg'p.predictable.measurable
  have hgb (z : Ω₁) (s : ℝ≥0) : |gm (s, z)| ≤ |Y s (π z)| := by
    by_cases hs : s ∈ Iic T
    · simp only [gm, roughVarianceLoading, indicator_of_mem hs, Y, le_refl]
    · simp only [gm, roughVarianceLoading, indicator_of_notMem hs, abs_zero, abs_nonneg]
  have hP₁ (t : ℝ≥0) : PathwiseSquareIntegrable 𝓕₁ t
      fun s z ↦ fractionalKernel α (t - s) * gm (s, z) :=
    pathwiseSquareIntegrable_fractionalKernel_mul hα t hg'p.predictable
      (fun z ↦ hYc (π z)) fun z s ↦ hgb z s
  have hdiff (t : ℝ≥0) : PathwiseSquareIntegrable 𝓕₁ t
      fun s z ↦ fractionalKernel α (t - s) * Y s (π z) :=
    pathwiseSquareIntegrable_fractionalKernel_mul hα t hYp (fun z ↦ hYc (π z)) fun _ _ ↦ le_rfl
  have hMσ : ‖ξ‖ₑ ^ 2 * (1 + M4) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩)
  have hgM : ∀ s ∈ Ioc 0 T, ∫⁻ z, ‖gm (s, z)‖ₑ ^ 2 ∂P₁ ≤
      ((‖ξ‖ₑ ^ 2 * (1 + M4)).toNNReal : ℝ≥0∞) := by
    intro s _
    rw [ENNReal.coe_toNNReal hMσ]
    have h1 (z : Ω₁) : ‖gm (s, z)‖ₑ ^ 2 ≤ ‖ξ‖ₑ ^ 2 * (1 + ‖V s z‖ₑ ^ (4 : ℝ)) := by
      have h2 : ‖gm (s, z)‖ₑ ≤ ‖ξ‖ₑ * ‖Real.sqrt (V s z)‖ₑ := by
        rw [← eNorm_mul]
        exact eNorm_le_iff_norm_le.2 (hgb z s)
      refine (pow_le_pow_left' h2 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul' le_rfl ?_
      have h3 : ‖Real.sqrt (V s z)‖ₑ ^ 2 ≤ ‖V s z‖ₑ := by
        rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt', Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
      refine h3.trans ?_
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      rcases le_total ‖V s z‖ₑ 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h (by norm_num)).trans le_add_self
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
      lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (hVM s))
  let b (s : ℝ≥0) (z : Ω₁) : ℝ := κ * (θ - V s z)
  have hbc (z : Ω₁) : Continuous fun s ↦ b s z :=
    continuous_const.mul (continuous_const.sub (hVc z))
  let D (t : ℝ≥0) (z : Ω₁) : ℝ :=
    ∫ s in Ioc 0 t, fractionalKernel α (t - s) * b s z ∂timeMeasure
  have hDc (z : Ω₁) : Continuous fun t ↦ D t z :=
    Volterra.continuous_kernel_integral hKm (integrableOn_fractionalKernel hα0) (hbc z)
  have hD0 (z : Ω₁) : D 0 z = 0 := by
    simp only [D, Ioc_self, Measure.restrict_empty, integral_zero_measure]
  have hbj : Measurable (Function.uncurry b) :=
    (measurable_const.sub (measurable_uncurry_of_continuous_of_measurable hVc hVm)).const_mul _
  have hDm (t : ℝ≥0) : Measurable (D t) :=
    (measurable_volterra_convolution hKm hbj).comp (measurable_const.prodMk measurable_id)
  let Z (t : ℝ≥0) (z : Ω₁) : ℝ := V t z - V 0 z - D t z
  have hZm (t : ℝ≥0) : Measurable (Z t) := ((hVm t).sub (hVm 0)).sub (hDm t)
  have hZc (z : Ω₁) : Continuous fun t ↦ Z t z := ((hVc z).sub continuous_const).sub (hDc z)
  have hZ0 : Z 0 =ᵐ[P₁] 0 := Eventually.of_forall fun z ↦ by
    simp only [Z, hD0, sub_self, Pi.zero_apply]
  obtain ⟨CZ, hCZtop, hZ4⟩ :=
    exists_lintegral_defect_rpow_four_le hα0 κ θ T hVc hVm hM4 hVM
  have hres (t : ℝ≥0) (ht : t ≤ T) :
      (fun z ↦ ∫ u in Ioc 0 t, Z (t - u) z ∂L) =ᵐ[P₁]
        localItoMod (hB₁.filtered ()) hg'p t := by
    filter_upwards [hrep T ()] with z h
    have := isFiniteMeasure_resolvent_Ioc hα₁ t
    have hint {f : ℝ≥0 → ℝ} (hf : Continuous f) :
        Integrable (fun u ↦ f (t - u)) (L.restrict (Ioc 0 t)) := by
      obtain ⟨N', hN'⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
        hf.continuousOn
      exact .of_bound (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable N'
        (ae_of_all _ fun u ↦ hN' _ ⟨zero_le, tsub_le_self⟩)
    have hbi : IntegrableOn (fun s ↦ b s z) (Ioc 0 t) timeMeasure :=
      ((hbc z).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hdrift : (∫ u in Ioc 0 t, D (t - u) z ∂L) = ∫ s in Ioc 0 t, b s z ∂timeMeasure :=
      integral_fractionalResolvent_drift_convolution hα0 hα₁
        (hbc z).measurable hbi
    have hsum := h t ht
    rw [Fintype.sum_unique] at hsum
    refine Eq.trans ?_ hsum
    change (∫ u, (V (t - u) z - V 0 z) - D (t - u) z ∂L.restrict (Ioc 0 t)) =
      resolvedPath α κ θ t (π z)
    have h1 : Integrable (fun u ↦ V (t - u) z - V 0 z) (L.restrict (Ioc 0 t)) :=
      hint (f := fun s ↦ V s z - V 0 z) ((hVc z).sub continuous_const)
    have h2 : Integrable (fun u ↦ D (t - u) z) (L.restrict (Ioc 0 t)) := hint (hDc z)
    rw [integral_sub h1 h2, hdrift]
    simp only [resolvedPath, min_eq_left ht]
    rfl
  have hconv := ae_eq_localItoMod_of_integral_fractionalResolvent (hB₁.filtered ())
    (hB₁c ()) hα hα₁ hgm hgM hZm hZc hZ0 hCZtop hZ4 hg'p (fun t _ ↦ hP₁ t) hres
  refine ⟨Ω₁, _, P₁, inferInstance, 𝓕₁, B₁, hB₁, fun t z _ ↦ V t z, hB₁c, ?_, ?_, M4, hM4,
    hVM⟩
  swap
  · exact hV0
  refine
    { adapted := fun t ↦
        (continuous_pi fun _ : Unit ↦ continuous_id).comp_stronglyMeasurable (hVad t)
      continuous := fun z ↦ continuous_pi fun _ ↦ hVc z
      drift := fun t _ i z ↦ ?_
      diffusion := fun t _ _ _ ↦ hdiff t
      equation := fun t ht ↦ ?_ }
  · change IntegrableOn (fun s ↦ fractionalKernel α (t - s) * b s z) (Ioc 0 t) timeMeasure
    have hk : Integrable (fun s ↦ fractionalKernel α (t - s)) (timeMeasure.restrict (Ioc 0 t)) :=
      (measurePreserving_sub_left_timeMeasure t).integrable_comp_of_integrable
        (integrableOn_fractionalKernel hα0 t)
    obtain ⟨N', hN'⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      (hbc z).continuousOn
    refine hk.mul_bdd (c := N') (hbc z).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hN' s (Ioc_subset_Icc_self hs)
  · filter_upwards [hconv t ht, hV0, localItoMod_congr (hB₁.filtered ()) (hB₁c ())
      (hP₁ t) (hdiff t) (ae_of_all _ fun z ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsT : s ∈ Iic T := hs.2.trans ht
        simp only [gm, roughVarianceLoading, indicator_of_mem hsT, Y])] with z h1 hz h2 i
    rw [Fintype.sum_unique]
    have h3 := h1.trans (h2 t le_rfl).symm
    have h0 : V 0 z = v₀ := hz.2
    change V t z = v₀ + D t z + localItoMod (hB₁.filtered ()) (hdiff t) t z
    rw [← h3, ← h0]
    simp only [Z]
    ring

end MathFinLib.Heston

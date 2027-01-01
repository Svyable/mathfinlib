/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.BrownianStrongMarkov
public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Dependence.IndepPast
public import MathFinLib.Probability.Gaussian.IsonormalProcess
public import MathFinLib.Probability.Martingales.DriftPath
public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # The information drift of a Gaussian signal

An observer knows from the start a noisy value `L = B_T + N` of a Brownian motion at a future time
`T`, where the noise `N ~ N(0, v)` is independent of the filtration `𝓕`. For this observer `B` is
no longer a Brownian motion: it has the **information drift** `α_s = (L − B_s)/(T + v − s)` before
`T`. For `v = 0` the observer knows `B_T` exactly and the drift is that of the Brownian bridge.

The proof is elementary. What is left of `B` after a time `s`, together with the noise, is
independent of `𝓕 s`, and the signal is a known value plus a signal of the same kind about the
restarted motion. So the statement about increments reduces to the time zero. There the value
`B_t − ∫₀ᵗ α ds` is in the closed linear span of the Gaussian process formed by `B` and `N`, hence
it is jointly Gaussian with `L`. Its covariance with `L` is `0` and its variance is `t`. Both are
time integrals of the covariances of the drift, moved out of the mean by Fubini's theorem. This uses
only that the `L²` norm `(T + v − s)^{-1/2}` of the drift is integrable, so no time near `T` has to
be excluded when `v = 0`.

## Main definitions

* `informationDrift`: the drift `α_s = (L − B_s)/(T + v − s)` for `s < T`, and `0` from `T` on.
* `IsNoisySignal`: the noise `L − B_T` has the law `N(0, v)` and is independent of the filtration.

## Main results

* `IsNoisySignal.of_eval`: `B_T` itself is a noisy signal with `v = 0`.
* `IsNoisySignal.isFilteredPreBrownian_sub_driftPath`: `B_t − ∫₀ᵗ α_s ds` is a Brownian motion on
  `𝓕 ∨ σ(L)`, for all times; `IsNoisySignal.ae_continuous_sub_driftPath`: almost every path is
  continuous; `IsNoisySignal.indepFun_sub_driftPath_signal`: it is independent of `L`.
* `IsNoisySignal.integral_sq_informationDrift`: `E[α_s²] = 1/(T + v − s)` for `s < T`.
* `IsNoisySignal.half_integral_sq_informationDrift`:
  `½ ∫₀ᵗ E[α_s²] ds = ½ log((T + v)/(T + v − t))` for `t ≤ T`, `t < T + v`.
* `IsNoisySignal.klDiv_path_signal`: this number is the mutual information between the path of `B`
  up to `t` and `L`, the relative entropy of their joint law with respect to the product of their
  laws.

## Scope

Every path of `B` is assumed continuous. The filtration on which the Brownian motion is stated is
`𝓕 ∨ σ(L)` itself, without the usual augmentation. The mutual information is that of `L` and the
path of `B`, not of the whole σ-algebra `𝓕 t`. Only Gaussian signals of this form are treated: the
drift of a general signal from the densities of its conditional law (Jacod's condition), and the
gain in expected logarithmic utility, are not proved.

## References

* [B. Øksendal and E. E. Røse, *A white noise approach to insider trading*][OksendalRose2015],
  Corollary 3.4 (the optimal portfolio for the exact future value, with this drift)
* [B. D'Auria and J. A. Salmerón, *Optimal portfolios with anticipating information on the
  stochastic interest rate*][DAuriaSalmeron2024], Proposition 3.6 (the drift for a
  Wiener integral known exactly)

The noisy signal and the formula for its mutual information are not in these sources.

## Tags

initial enlargement of filtration, insider information, Brownian bridge, information drift, mutual
information, MSC 60G44, MSC 60J65, MSC 94A17
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc timeMeasure_singleton
  measurableEmbedding_nnrealCoe setIntegral_timeMeasure_Ioc_eq_intervalIntegral
  setIntegral_timeMeasure_add_left)
open MathFinLib.AdaptedDrift
open scoped NNReal ENNReal InnerProductSpace

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Time integrals of square-integrable processes -/

section TimeIntegral

variable {α : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}

/-- The Cauchy–Schwarz inequality in `ℝ≥0∞`. -/
private lemma lintegral_enorm_mul_le {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hg : AEStronglyMeasurable g P) :
    ∫⁻ ω, ‖f ω‖ₑ * ‖g ω‖ₑ ∂P
      ≤ (∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  simpa only [ENNReal.rpow_two, Pi.mul_apply] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf.eNorm hg.eNorm

private lemma measurable_norm [SFinite P] (hα : Measurable (Function.uncurry α)) :
    Measurable fun s ↦ (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) :=
  (Measurable.lintegral_prod_right' (f := fun p : ℝ≥0 × Ω ↦ ‖α p.1 p.2‖ₑ ^ 2)
    (hα.eNorm.pow_const 2)).pow_const _

/-- The time integral of a process is square integrable if the `L²` norms of its values are
integrable in time. -/
private lemma memLp_two_driftPath [SFinite P] (hα : Measurable (Function.uncurry α))
    (h : ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞) :
    MemLp (driftPath α t) 2 P := by
  have hαs (s : ℝ≥0) : Measurable (α s) := hα.comp measurable_prodMk_left
  set e : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in Ioc 0 t, ‖α s ω‖ₑ ∂timeMeasure
  have hem : Measurable e := Measurable.lintegral_prod_left' hα.eNorm
  have hm : StronglyMeasurable (driftPath α t) :=
    StronglyMeasurable.integral_prod_left' (f := fun p : ℝ≥0 × Ω ↦ α p.1 p.2) hα.stronglyMeasurable
  have h1 (s : ℝ≥0) : ∫⁻ ω, ‖α s ω‖ₑ * e ω ∂P
      ≤ (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ)
        * ∫⁻ r in Ioc 0 t, (∫⁻ ω, ‖α r ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂timeMeasure := by
    have h2 (ω : Ω) : ‖α s ω‖ₑ * e ω = ∫⁻ r in Ioc 0 t, ‖α s ω‖ₑ * ‖α r ω‖ₑ ∂timeMeasure :=
      (lintegral_const_mul' _ _ eNorm_ne_top).symm
    simp_rw [h2]
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine (lintegral_mono fun r ↦ lintegral_enorm_mul_le (hαs s).aestronglyMeasurable
      (hαs r).aestronglyMeasurable).trans_eq ?_
    exact lintegral_const_mul _ (measurable_norm hα)
  refine (memLp_two_iff_lintegral hm.aestronglyMeasurable).2 (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top h h) ?_)
  calc ∫⁻ ω, ‖driftPath α t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Ioc 0 t, ‖α s ω‖ₑ * e ω ∂timeMeasure ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [lintegral_mul_const _ (by fun_prop), sq]
        exact mul_le_mul' (eNorm_integral_le_lintegral_eNorm _)
          (eNorm_integral_le_lintegral_eNorm _)
    _ = ∫⁻ s in Ioc 0 t, ∫⁻ ω, ‖α s ω‖ₑ * e ω ∂P ∂timeMeasure :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ _ := by
        exact (lintegral_mono fun s ↦ h1 s).trans_eq (lintegral_mul_const _ (measurable_norm hα))

/-- The product of a square-integrable variable and such a process is integrable on
`(0, t] × Ω`. -/
private lemma integrable_mul_process [SFinite P] (hα : Measurable (Function.uncurry α))
    (h : ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞)
    {V : Ω → ℝ} (hV : MemLp V 2 P) :
    Integrable (fun p : ℝ≥0 × Ω ↦ V p.2 * α p.1 p.2) ((timeMeasure.restrict (Ioc 0 t)).prod P) := by
  have hαs (s : ℝ≥0) : Measurable (α s) := hα.comp measurable_prodMk_left
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ V p.2 * α p.1 p.2)
      ((timeMeasure.restrict (Ioc 0 t)).prod P) :=
    hV.aestronglyMeasurable.comp_snd.mul hα.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
  calc ∫⁻ s in Ioc 0 t, ∫⁻ ω, ‖V ω * α s ω‖ₑ ∂P ∂timeMeasure
      ≤ ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ)
          * (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂timeMeasure := by
        refine lintegral_mono fun s ↦ ?_
        simp only [eNorm_mul]
        exact lintegral_enorm_mul_le hV.aestronglyMeasurable (hαs s).aestronglyMeasurable
    _ = (∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ)
          * ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂timeMeasure :=
        lintegral_const_mul _ (measurable_norm hα)
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        ((memLp_two_iff_lintegral hV.aestronglyMeasurable).1 hV)) (lt_top_iff_ne_top.2 h)

/-- Fubini's theorem for the time integral of such a process. -/
private lemma integral_mul_driftPath [SFinite P] (hα : Measurable (Function.uncurry α))
    (h : ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞)
    {V : Ω → ℝ} (hV : MemLp V 2 P) :
    ∫ ω, V ω * driftPath α t ω ∂P = ∫ s in Ioc 0 t, ∫ ω, V ω * α s ω ∂P ∂timeMeasure := by
  rw [integral_integral_swap (integrable_mul_process hα h hV)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (integral_const_mul _ _).symm)

/-- Almost every path of such a process is integrable. -/
private lemma ae_integrableOn_process [IsFiniteMeasure P] (hα : Measurable (Function.uncurry α))
    (h : ∫⁻ s in Ioc 0 t, (∫⁻ ω, ‖α s ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ α s ω) (Ioc 0 t) timeMeasure := by
  have h1 := (integrable_mul_process hα h (memLp_const (1 : ℝ))).prod_left_ae
  simp only [one_mul] at h1
  exact h1

/-- The time integral of a deterministic function times a process with continuous paths is
measurable for every σ-algebra for which the values of the process are. -/
private lemma measurable_setIntegral_mul {Ω : Type*} {_ : MeasurableSpace Ω} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : ∀ s, Measurable (Z s)) (hc : ∀ ω, Continuous fun s ↦ Z s ω) {g : ℝ≥0 → ℝ}
    (hg : Measurable g) (t : ℝ≥0) :
    Measurable fun ω ↦ ∫ s in Ioc 0 t, g s * Z s ω ∂timeMeasure :=
  (StronglyMeasurable.integral_prod_left' (f := fun p : ℝ≥0 × Ω ↦ g p.1 * Z p.1 p.2)
    ((hg.comp measurable_fst).mul
      (measurable_uncurry_of_continuous_of_measurable hc hZ)).stronglyMeasurable).measurable

/-- A function on `ℝ` that is integrable over `(0, t]` is integrable for the time measure. -/
private lemma integrableOn_timeMeasure {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t) :
    IntegrableOn (fun s : ℝ≥0 ↦ f s) (Ioc 0 t) timeMeasure := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) t = Ioc 0 t := by ext; simp
  have h := (measurableEmbedding_nnrealCoe.integrableOn_map_iff (f := f) (μ := timeMeasure)
    (s := Ioc (0 : ℝ) t)).1 (by
      rw [timeMeasure, measurableEmbedding_nnrealCoe.map_comap]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.2).1 hf).mono_measure
        Measure.restrict_le_self)
  rwa [hpre] at h

end TimeIntegral

/-- The product of two square-integrable variables is integrable. -/
private lemma integrable_fun_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  hf.integrable_mul hg

/-! ### Variables in the closed span of a Gaussian process -/

/-- Square-integrable variables are jointly Gaussian and centred if each of them is orthogonal to
every variable that is orthogonal to a given centred Gaussian process: they are in the closed
linear span of the process. -/
private theorem isGaussianProcess_of_forall_orthogonal {S κ : Type*} {X : S → Ω → ℝ}
    (hX : IsGaussianProcess X P) (h0 : ∀ s, ∫ ω, X s ω ∂P = 0) {D : κ → Ω → ℝ}
    (hD : ∀ j, MemLp (D j) 2 P)
    (h : ∀ V : Ω → ℝ, MemLp V 2 P → (∀ s, ∫ ω, V ω * X s ω ∂P = 0) → ∀ j, ∫ ω, V ω * D j ω ∂P = 0) :
    IsGaussianProcess D P := by
  have hXm (s : S) : MemLp (X s) 2 P := (hX.hasGaussianLaw_eval s).memLp_two
  let k : S → Lp ℝ 2 P := fun s ↦ (hXm s).toLp
  let K : Submodule ℝ (Lp ℝ 2 P) := (Submodule.span ℝ (range k)).topologicalClosure
  have hkK (s : S) : k s ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self s))
  let k' : S → K := fun s ↦ ⟨k s, hkK s⟩
  have hdense : Dense (Submodule.span ℝ (range k') : Set K) := by
    have h1 : ((↑) : K → Lp ℝ 2 P) '' (Submodule.span ℝ (range k') : Set K)
        = (Submodule.span ℝ (range k) : Set (Lp ℝ 2 P)) := by
      rw [← Submodule.coe_subtype, ← Submodule.map_coe, Submodule.map_span, ← range_comp]
      rfl
    exact Subtype.dense_iff.2 fun x hx ↦ (congrArg closure h1).ge hx
  have hW : IsIsonormal K.subtypeₗᵢ :=
    .of_isGaussianProcess hX h0 (k := k') hdense fun s ↦ (hXm s).coeFn_toLp
  have hDK (j : κ) : (hD j).toLp ∈ K := by
    rw [show K = (Submodule.span ℝ (range k))ᗮᗮ from
      (Submodule.orthogonal_orthogonal_eq_closure _).symm, Submodule.mem_orthogonal]
    intro w hw
    have hin {f : Ω → ℝ} (hf : MemLp f 2 P) : ⟪w, hf.toLp⟫_ℝ = ∫ ω, w ω * f ω ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with ω hω
      simp [hω, mul_comm]
    rw [hin]
    refine h w (Lp.memLp w) (fun s ↦ ?_) j
    rw [← hin (hXm s), real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hw _ (Submodule.subset_span (mem_range_self s))
  refine ⟨fun I ↦ (hW.hasGaussianLaw_pi fun j : I ↦ (⟨_, hDK j⟩ : K)).congr ?_⟩
  filter_upwards [ae_all_iff.2 fun j : I ↦ (hD j).coeFn_toLp] with ω hω
  exact funext fun j ↦ hω j

/-! ### The drift -/

/-- The factor `1/(T + v − s)` of the information drift before `T`, and `0` from `T` on. -/
private noncomputable def signalGain (T v s : ℝ≥0) : ℝ :=
  if s < T then ((T : ℝ) + v - s)⁻¹ else 0

/-- **The information drift** of a signal `L = B_T + N` with `N ~ N(0, v)`: at a time `s < T` it is
`(L − B_s)/(T + v − s)`, and from `T` on it is `0`. For `v = 0` it is the drift of the Brownian
bridge to `L = B_T`. -/
noncomputable def informationDrift (B : ℝ≥0 → Ω → ℝ) (L : Ω → ℝ) (T v s : ℝ≥0) (ω : Ω) : ℝ :=
  if s < T then (L ω - B s ω) / ((T : ℝ) + v - s) else 0

/-- `L` is a **noisy signal** of `B_T` with noise variance `v`: the noise `L − B_T` has the law
`N(0, v)` and is independent of the whole filtration. -/
structure IsNoisySignal (B : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (L : Ω → ℝ)
    (T v : ℝ≥0) : Prop where
  measurable : Measurable L
  hasLaw : HasLaw (fun ω ↦ L ω - B T ω) (gaussianReal 0 v) P
  indep : Indep (MeasurableSpace.comap (fun ω ↦ L ω - B T ω) inferInstance) (⨆ t, 𝓕 t) P

private lemma informationDrift_eq (B : ℝ≥0 → Ω → ℝ) (L : Ω → ℝ) (T v s : ℝ≥0) (ω : Ω) :
    informationDrift B L T v s ω = signalGain T v s * (L ω - B s ω) := by
  unfold informationDrift signalGain
  split_ifs <;> ring

private lemma measurable_signalGain (T v : ℝ≥0) : Measurable (signalGain T v) :=
  Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private lemma measurable_informationDrift {B : ℝ≥0 → Ω → ℝ} (hB : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {L : Ω → ℝ} (hL : Measurable L) (T v : ℝ≥0) :
    Measurable (Function.uncurry (informationDrift B L T v)) := by
  have h : Function.uncurry (informationDrift B L T v)
      = fun p : ℝ≥0 × Ω ↦ signalGain T v p.1 * (L p.2 - B p.1 p.2) :=
    funext fun p ↦ informationDrift_eq B L T v p.1 p.2
  rw [h]
  exact ((measurable_signalGain T v).comp measurable_fst).mul
    ((hL.comp measurable_snd).sub (measurable_uncurry_of_continuous_of_measurable hBc hB))

/-! ### Time integrals of the covariances -/

/-- A time integral over `(0, t]` of a function that vanishes from `T` on. -/
private lemma setIntegral_eq_intervalIntegral {T t : ℝ≥0} {F : ℝ≥0 → ℝ} {k : ℝ → ℝ}
    (h0 : ∀ s, T ≤ s → F s = 0) (h : ∀ s, s < min T t → F s = k s) :
    ∫ s in Ioc 0 t, F s ∂timeMeasure = ∫ x in (0 : ℝ)..(min T t : ℝ≥0), k x := by
  rw [← NNReal.coe_zero, ← setIntegral_timeMeasure_Ioc_eq_intervalIntegral zero_le k,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right (min_le_right T t)) fun s hs ↦ h0 s ?_]
  · refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ s ∂timeMeasure, s ≠ min T t := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using timeMeasure_singleton (min T t)
    filter_upwards [hne] with s hs hs'
    exact h s (lt_of_le_of_ne hs'.2 hs)
  · by_contra hsT
    exact hs.2 ⟨hs.1.1, le_min (not_le.1 hsT).le hs.1.2⟩

private lemma integral_inv_sub {c s : ℝ} (h0 : 0 ≤ s) (h : s < c) :
    ∫ x in (0 : ℝ)..s, (c - x)⁻¹ = Real.log c - Real.log (c - s) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x⁻¹) c, sub_zero,
    integral_inv_of_pos (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]

private lemma intervalIntegrable_inv_sub {c s : ℝ} (h0 : 0 ≤ s) (h : s < c) :
    IntervalIntegrable (fun x ↦ (c - x)⁻¹) volume 0 s :=
  ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by
    rw [uIcc_of_le h0] at hx
    linarith [hx.2])

/-- `1 − (c − m)/(c − x) = (m − x)/(c − x)` is integrable on `[0, m]`, also for `m = c`. -/
private lemma intervalIntegrable_one_sub {c m : ℝ} (h0 : 0 ≤ m) (h : m ≤ c) :
    IntervalIntegrable (fun x ↦ 1 - (c - m) * (c - x)⁻¹) volume 0 m := by
  rcases h.eq_or_lt with rfl | h
  · simp
  · exact intervalIntegrable_const.sub ((intervalIntegrable_inv_sub h0 h).const_mul _)

/-- `∫₀ᵐ log(c/(c − x)) dx = ∫₀ᵐ (m − x)/(c − x) dx`. -/
private lemma integral_log_sub {c m : ℝ} (h0 : 0 ≤ m) (h : m ≤ c) :
    ∫ x in (0 : ℝ)..m, (Real.log c - Real.log (c - x))
      = ∫ x in (0 : ℝ)..m, (1 - (c - m) * (c - x)⁻¹) := by
  have hl : IntervalIntegrable (fun x ↦ Real.log (c - x)) volume 0 m := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := c) (b := c - m)).comp_sub_left c
  rw [intervalIntegral.integral_sub intervalIntegrable_const hl,
    intervalIntegral.integral_comp_sub_left Real.log c, integral_log,
    intervalIntegral.integral_const]
  rcases h.eq_or_lt with rfl | h
  · simp
  · rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegrable_inv_sub h0 h).const_mul _), intervalIntegral.integral_const_mul,
      integral_inv_sub h0 h, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring

/-- The inner integral of the second moment of the drift path. -/
private lemma integral_inv_sub_min {c m s : ℝ} (h0 : 0 ≤ s) (hs : s < m) (h : m ≤ c) :
    ∫ x in (0 : ℝ)..m, (c - min x s)⁻¹
      = (Real.log c - Real.log (c - s)) + (1 - (c - m) * (c - s)⁻¹) := by
  have hc : Continuous fun x ↦ (c - min x s)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x ↦ by linarith [min_le_right x s]
  have hcs : c - s ≠ 0 := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s m)]
  congr 1
  · rw [← integral_inv_sub h0 (hs.trans_le h)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h0] at hx
    simp only [min_eq_left hx.2]
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (c - s)⁻¹) fun x hx ↦ ?_,
      intervalIntegral.integral_const, smul_eq_mul]
    · field_simp
      ring
    · rw [uIcc_of_le hs.le] at hx
      simp only [min_eq_right hx.1]

/-! ### The decomposition at time zero -/

section Core

variable {W : ℝ≥0 → Ω → ℝ} {N : Ω → ℝ} {τ v : ℝ≥0}

/-- A Brownian motion and an independent centred Gaussian variable form a Gaussian process. -/
private lemma isGaussianProcess_option (hW : IsPreBrownianReal W P)
    (hN : HasLaw N (gaussianReal 0 v) P) (hi : IndepFun (fun ω u ↦ W u ω) N P) :
    IsGaussianProcess (fun o : Option ℝ≥0 ↦ o.elim N W) P := by
  refine ⟨fun I ↦ ?_⟩
  let J : Finset ℝ≥0 := I.eraseNone
  have h1 : HasGaussianLaw (fun ω ↦ (J.restrict (W · ω), N ω)) P :=
    IndepFun.hasGaussianLaw (hW.isGaussianProcess.hasGaussianLaw J) hN.hasGaussianLaw
      (hi.comp (φ := fun (w : ℝ≥0 → ℝ) (u : J) ↦ w u) (by fun_prop) measurable_id)
  let Λ : ((J → ℝ) × ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i ↦
    match i with
    | ⟨none, _⟩ => ContinuousLinearMap.snd ℝ _ _
    | ⟨some u, hu⟩ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ)
        ⟨u, Finset.mem_eraseNone.2 hu⟩).comp (ContinuousLinearMap.fst ℝ _ _)
  convert h1.map_fun Λ using 2 with ω
  ext ⟨i, hi⟩
  cases i <;> rfl

variable (hW : IsPreBrownianReal W P) (hWm : ∀ u, Measurable (W u))
  (hWc : ∀ ω, Continuous fun u ↦ W u ω) (hNm : Measurable N)
  (hN : HasLaw N (gaussianReal 0 v) P) (hi : IndepFun (fun ω u ↦ W u ω) N P)

include hW in
private lemma integral_eval_mul_eval (a b : ℝ≥0) :
    ∫ ω, W a ω * W b ω ∂P = min (a : ℝ) b := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h := hW.covariance_eval a b
  rw [covariance_eq_sub (hW.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
    (hW.isGaussianProcess.hasGaussianLaw_eval b).memLp_two, hW.integral_eval, zero_mul,
    sub_zero] at h
  simpa only [Pi.mul_apply, NNReal.coe_min] using h

include hN in
private lemma integral_noise_mul_noise : ∫ ω, N ω * N ω ∂P = v := by
  have h := hN.integral_comp (f := fun x : ℝ ↦ x * x) (by fun_prop)
  simp only [Function.comp_def] at h
  rw [h]
  simpa only [sq] using integral_sq_gaussianReal v

include hW hN hi in
private lemma integral_noise_mul_eval (u : ℝ≥0) : ∫ ω, N ω * W u ω ∂P = 0 := by
  have h : IndepFun N (W u) P := (hi.comp (measurable_pi_apply u) measurable_id).symm
  rw [h.integral_fun_mul_eq_mul_integral hN.aemeasurable.aestronglyMeasurable
    (hW.aemeasurable u).aestronglyMeasurable, hW.integral_eval, mul_zero]

include hW hN in
private lemma memLp_signal : MemLp (fun ω ↦ W τ ω + N ω) 2 P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval τ).memLp_two.add hN.hasGaussianLaw.memLp_two

include hW hN hi in
private lemma integral_signal_mul_eval (b : ℝ≥0) :
    ∫ ω, (W τ ω + N ω) * W b ω ∂P = min (τ : ℝ) b := by
  have hWi (u : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  simp_rw [add_mul]
  rw [integral_add (integrable_fun_mul (hWi τ) (hWi b))
    (integrable_fun_mul hN.hasGaussianLaw.memLp_two (hWi b)), integral_eval_mul_eval hW,
    integral_noise_mul_eval hW hN hi, add_zero]

include hW hN hi in
private lemma integral_signal_mul_signal :
    ∫ ω, (W τ ω + N ω) * (W τ ω + N ω) ∂P = (τ : ℝ) + v := by
  have hWi := (hW.isGaussianProcess.hasGaussianLaw_eval τ).memLp_two
  have hNi := hN.hasGaussianLaw.memLp_two
  have h (ω : Ω) : (W τ ω + N ω) * (W τ ω + N ω)
      = (W τ ω + N ω) * W τ ω + (N ω * W τ ω + N ω * N ω) := by ring
  simp_rw [h]
  have h1 : Integrable (fun ω ↦ N ω * W τ ω + N ω * N ω) P :=
    (integrable_fun_mul hNi hWi).add (integrable_fun_mul hNi hNi)
  rw [integral_add (integrable_fun_mul (memLp_signal hW hN) hWi) h1,
    integral_add (integrable_fun_mul hNi hWi) (integrable_fun_mul hNi hNi),
    integral_signal_mul_eval hW hN hi, integral_noise_mul_eval hW hN hi,
    integral_noise_mul_noise hN, min_self, zero_add]

include hW hN in
/-- The mean of the product with a value of the drift. -/
private lemma integral_mul_informationDrift {V : Ω → ℝ} (hV : MemLp V 2 P) (s : ℝ≥0) :
    ∫ ω, V ω * informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω ∂P
      = signalGain τ v s * (∫ ω, (W τ ω + N ω) * V ω ∂P - ∫ ω, V ω * W s ω ∂P) := by
  have hWi (u : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have h (ω : Ω) : V ω * informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω
      = signalGain τ v s * ((W τ ω + N ω) * V ω - V ω * W s ω) := by
    rw [informationDrift_eq]; ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub
    (integrable_fun_mul (memLp_signal hW hN) hV) (integrable_fun_mul hV (hWi s))]

include hW hN hi in
/-- The covariance of the drift with the Brownian motion. -/
private lemma integral_eval_mul_informationDrift (b s : ℝ≥0) :
    ∫ ω, W b ω * informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω ∂P
      = signalGain τ v s * (min (τ : ℝ) b - min (b : ℝ) s) := by
  rw [integral_mul_informationDrift hW hN (hW.isGaussianProcess.hasGaussianLaw_eval b).memLp_two,
    integral_signal_mul_eval hW hN hi, integral_eval_mul_eval hW]

include hW hN hi in
/-- The covariance of the drift with the signal is `1` before `τ`. -/
private lemma integral_signal_mul_informationDrift {s : ℝ≥0} (hs : s < τ) :
    ∫ ω, (W τ ω + N ω) * informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω ∂P = 1 := by
  have hs' : (s : ℝ) < τ := hs
  have hc : (τ : ℝ) + v - s ≠ 0 := by linarith [v.coe_nonneg]
  rw [integral_mul_informationDrift hW hN (memLp_signal hW hN), integral_signal_mul_signal hW hN hi,
    integral_signal_mul_eval hW hN hi, min_eq_right hs'.le, signalGain, ite_eq_left hs,
    inv_mul_cancel₀ hc]

include hW hN in
private lemma memLp_informationDrift (s : ℝ≥0) :
    MemLp (informationDrift W (fun ω ↦ W τ ω + N ω) τ v s) 2 P := by
  have hWi (u : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  exact (((memLp_signal hW hN).sub (hWi s)).const_mul
    (signalGain τ v s)).ae_eq (ae_of_all _ fun ω ↦ (informationDrift_eq W _ τ v s ω).symm)

include hW hN hi in
/-- The covariance of two values of the drift before `τ` is `1/(τ + v − min r s)`. -/
private lemma integral_informationDrift_mul {r s : ℝ≥0} (hr : r < τ) (hs : s < τ) :
    ∫ ω, informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω
        * informationDrift W (fun ω ↦ W τ ω + N ω) τ v r ω ∂P
      = ((τ : ℝ) + v - min (r : ℝ) s)⁻¹ := by
  have hr' : (r : ℝ) < τ := hr
  have hs' : (s : ℝ) < τ := hs
  have hcr : (τ : ℝ) + v - r ≠ 0 := by linarith [v.coe_nonneg]
  have hcs : (τ : ℝ) + v - s ≠ 0 := by linarith [v.coe_nonneg]
  rw [integral_mul_informationDrift hW hN (memLp_informationDrift hW hN s),
    integral_signal_mul_informationDrift hW hN hi hs]
  simp_rw [mul_comm (informationDrift W _ τ v s _) (W r _)]
  rw [integral_eval_mul_informationDrift hW hN hi, signalGain, signalGain, ite_eq_left hr,
    ite_eq_left hs,
    min_eq_right hr'.le]
  rcases le_total (r : ℝ) s with h | h
  · rw [min_eq_left h, sub_self, mul_zero, sub_zero, mul_one]
  · rw [min_eq_right h]
    field_simp
    ring

include hW hN hi in
/-- **The size of the drift**: `E[α_s²] = 1/(τ + v − s)` before `τ`. -/
private lemma integral_sq_informationDrift_core {s : ℝ≥0} (hs : s < τ) :
    ∫ ω, informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω ^ 2 ∂P = ((τ : ℝ) + v - s)⁻¹ := by
  simpa only [sq, min_self] using integral_informationDrift_mul hW hN hi hs hs

include hW hN hi in
/-- The `L²` norms of the drift are integrable in time: they are `(τ + v − s)^{-1/2}`. -/
private lemma lintegral_norm_informationDrift_ne_top (δ : ℝ≥0) :
    ∫⁻ s in Ioc 0 δ, (∫⁻ ω, ‖informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω‖ₑ ^ 2 ∂P)
      ^ (1 / 2 : ℝ) ∂timeMeasure ≠ ∞ := by
  let f : ℝ → ℝ := fun x ↦ ((τ : ℝ) + v - x) ^ (-(1 / 2) : ℝ)
  have hf : IntegrableOn (fun s : ℝ≥0 ↦ f s) (Ioc 0 τ) timeMeasure := by
    refine integrableOn_timeMeasure ?_
    simpa [f] using (intervalIntegral.intervalIntegrable_rpow' (a := (τ : ℝ) + v) (b := v)
      (r := -(1 / 2)) (by norm_num)).comp_sub_left ((τ : ℝ) + v) (by simp)
  have hle : ∫⁻ s in Ioc 0 δ, (∫⁻ ω, ‖informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω‖ₑ ^ 2 ∂P)
      ^ (1 / 2 : ℝ) ∂timeMeasure
      ≤ ∫⁻ s in Ioc 0 τ, ENNReal.ofReal (f s) ∂timeMeasure := by
    refine le_trans (setLIntegral_mono' (g := (Ioc 0 τ).indicator fun s ↦ ENNReal.ofReal (f s))
      (measurableSet_Ioc : MeasurableSet (Ioc 0 δ)) fun s hs ↦ ?_)
      ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator measurableSet_Ioc _))
    rcases lt_or_ge s τ with hsτ | hsτ
    · have hs' : (s : ℝ) < τ := hsτ
      have hc : 0 < (τ : ℝ) + v - s := by linarith [v.coe_nonneg]
      have h1 : ∫⁻ ω, ‖informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω‖ₑ ^ 2 ∂P
          = ENNReal.ofReal ((τ : ℝ) + v - s)⁻¹ := by
        rw [← integral_sq_informationDrift_core hW hN hi hsτ, ofReal_integral_eq_lintegral_ofReal
          (memLp_informationDrift hW hN s).integrable_sq (ae_of_all _ fun ω ↦ sq_nonneg _)]
        refine lintegral_congr fun ω ↦ ?_
        rw [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
      rw [indicator_of_mem (show s ∈ Ioc 0 τ from ⟨hs.1, hsτ.le⟩), h1,
        ENNReal.ofReal_rpow_of_pos (inv_pos.2 hc),
        Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
    · have h1 (ω : Ω) : informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω = 0 :=
        ite_eq_right hsτ.not_gt
      simp [h1]
  exact ne_top_of_le_ne_top hf.lintegral_lt_top.ne hle

include hW hWm hWc hNm hN hi in
/-- **The decomposition at time zero.** Without its drift the Brownian motion has the law
`N(0, δ)` at the time `δ`, and it is independent of the signal. -/
private theorem hasLaw_indepFun_core (δ : ℝ≥0) :
    HasLaw (fun ω ↦ W δ ω - driftPath (informationDrift W (fun ω ↦ W τ ω + N ω) τ v) δ ω)
        (gaussianReal 0 δ) P ∧
      IndepFun (fun ω ↦ W δ ω - driftPath (informationDrift W (fun ω ↦ W τ ω + N ω) τ v) δ ω)
        (fun ω ↦ W τ ω + N ω) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  set L : Ω → ℝ := fun ω ↦ W τ ω + N ω with hL
  set α := informationDrift W L τ v with hα
  set A := driftPath α δ with hA
  have hWi (u : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hNi := hN.hasGaussianLaw.memLp_two
  have hLi : MemLp L 2 P := memLp_signal hW hN
  have hαm : Measurable (Function.uncurry α) :=
    measurable_informationDrift hWm hWc ((hWm τ).add hNm) τ v
  have hfin := lintegral_norm_informationDrift_ne_top (τ := τ) hW hN hi δ
  have hAi : MemLp A 2 P := memLp_two_driftPath hαm hfin
  have hFub {V : Ω → ℝ} (hV : MemLp V 2 P) := integral_mul_driftPath hαm hfin hV
  set U : Ω → ℝ := fun ω ↦ W δ ω - A ω with hU
  have hUi : MemLp U 2 P := (hWi δ).sub hAi
  have h0 : ∀ o : Option ℝ≥0, ∫ ω, (o.elim N W : Ω → ℝ) ω ∂P = 0
    | none => hN.integral_eq.trans integral_id_gaussianReal
    | some u => hW.integral_eval u
  -- the value and the signal are jointly Gaussian
  have hpair : IsGaussianProcess (fun b : Bool ↦ if b then U else L) P := by
    refine isGaussianProcess_of_forall_orthogonal (isGaussianProcess_option hW hN hi) h0
      (fun b ↦ by cases b <;> simpa) fun V hV hort ↦ ?_
    have hVW (u : ℝ≥0) : ∫ ω, V ω * W u ω ∂P = 0 := hort (some u)
    have hVL : ∫ ω, L ω * V ω ∂P = 0 := by
      have h (ω : Ω) : L ω * V ω = V ω * W τ ω + V ω * N ω := by rw [hL]; ring
      simp_rw [h]
      rw [integral_add (integrable_fun_mul hV (hWi τ)) (integrable_fun_mul hV hNi), hVW,
        show ∫ ω, V ω * N ω ∂P = 0 from hort none, add_zero]
    have hVA : ∫ ω, V ω * A ω ∂P = 0 := by
      rw [hFub hV]
      simp_rw [hα, hL, integral_mul_informationDrift hW hN hV]
      simp only [hL] at hVL
      simp [hVL, hVW]
    intro b
    cases b
    · simpa [mul_comm] using hVL
    · simp only [ite_true, hU, mul_sub]
      rw [integral_sub (integrable_fun_mul hV (hWi δ)) (integrable_fun_mul hV hAi), hVW,
        hVA, sub_zero]
  have hUL : HasGaussianLaw (fun ω ↦ (U ω, L ω)) P := by
    simpa using hpair.hasGaussianLaw_prodMk (s := true) (t := false)
  -- the means
  have hU0 : ∫ ω, U ω ∂P = 0 := by
    have h := hFub (memLp_const (1 : ℝ))
    simp_rw [hα, hL, integral_mul_informationDrift hW hN (memLp_const (1 : ℝ))] at h
    have hL0 : ∫ ω, (W τ ω + N ω) ∂P = 0 := by
      rw [integral_add (hW.integrable_eval τ) (hNi.integrable one_le_two), hW.integral_eval,
        show ∫ ω, N ω ∂P = 0 from h0 none, add_zero]
    simp only [mul_one, one_mul, hL0, hW.integral_eval, sub_zero, mul_zero, integral_zero] at h
    rw [hU, integral_sub (hW.integrable_eval δ) (hAi.integrable one_le_two), hW.integral_eval]
    simpa using h
  -- the covariance with the signal
  have hm : ((min τ δ : ℝ≥0) : ℝ) = min (τ : ℝ) δ := NNReal.coe_min τ δ
  have hmc : ((min τ δ : ℝ≥0) : ℝ) ≤ (τ : ℝ) + v := by
    rw [hm]; exact (min_le_left _ _).trans (by simp)
  have hcov : ∫ ω, L ω * U ω ∂P = 0 := by
    have h1 : ∫ ω, L ω * A ω ∂P = min (τ : ℝ) δ := by
      rw [hFub hLi, setIntegral_eq_intervalIntegral (T := τ) (k := fun _ ↦ 1)
        (fun s hs ↦ ?_) fun s hs ↦ ?_]
      · simp [hm]
      · simp [hα, informationDrift, hs.not_gt]
      · exact integral_signal_mul_informationDrift hW hN hi (hs.trans_le (min_le_left _ _))
    simp only [hU, mul_sub]
    rw [integral_sub (integrable_fun_mul hLi (hWi δ)) (integrable_fun_mul hLi hAi), h1,
      integral_signal_mul_eval hW hN hi, sub_self]
  -- the variance
  have hWA : ∫ ω, W δ ω * A ω ∂P = ∫ x in (0 : ℝ)..(min τ δ : ℝ≥0),
      (1 - ((τ : ℝ) + v - (min τ δ : ℝ≥0)) * ((τ : ℝ) + v - x)⁻¹) := by
    rw [hFub (hWi δ), setIntegral_eq_intervalIntegral (T := τ) (fun s hs ↦ ?_) fun s hs ↦ ?_]
    · simp [hα, informationDrift, hs.not_gt]
    · have hsτ : s < τ := hs.trans_le (min_le_left _ _)
      have hsδ : (s : ℝ) ≤ δ := (hs.trans_le (min_le_right _ _)).le
      have hsτ' : (s : ℝ) < τ := hsτ
      have hc : (τ : ℝ) + v - s ≠ 0 := by linarith [v.coe_nonneg]
      rw [hα, hL, integral_eval_mul_informationDrift hW hN hi, signalGain, ite_eq_left hsτ,
        min_eq_right hsδ, hm]
      field_simp
      ring
  have hAA : ∫ ω, A ω * A ω ∂P = 2 * ∫ ω, W δ ω * A ω ∂P := by
    rw [hWA, hFub hAi, setIntegral_eq_intervalIntegral (T := τ)
      (k := fun x ↦ (Real.log ((τ : ℝ) + v) - Real.log ((τ : ℝ) + v - x))
        + (1 - ((τ : ℝ) + v - (min τ δ : ℝ≥0)) * ((τ : ℝ) + v - x)⁻¹))
      (fun s hs ↦ ?_) fun s hs ↦ ?_]
    · have hl : IntervalIntegrable (fun x ↦ Real.log ((τ : ℝ) + v) - Real.log ((τ : ℝ) + v - x))
          volume 0 (min τ δ : ℝ≥0) := by
        refine intervalIntegrable_const.sub ?_
        simpa using (intervalIntegral.intervalIntegrable_log' (a := (τ : ℝ) + v)
          (b := (τ : ℝ) + v - (min τ δ : ℝ≥0))).comp_sub_left ((τ : ℝ) + v)
      rw [intervalIntegral.integral_add hl (intervalIntegrable_one_sub (NNReal.coe_nonneg _) hmc),
        integral_log_sub (NNReal.coe_nonneg _) hmc, two_mul]
    · simp [hα, informationDrift, hs.not_gt]
    · have hsτ : s < τ := hs.trans_le (min_le_left _ _)
      have hαi : MemLp (α s) 2 P := memLp_informationDrift hW hN s
      simp_rw [mul_comm (A _) (α s _)]
      rw [hFub hαi, setIntegral_eq_intervalIntegral (T := τ)
        (k := fun x ↦ ((τ : ℝ) + v - min x s)⁻¹) (fun r hr ↦ ?_) fun r hr ↦ ?_]
      · exact integral_inv_sub_min s.coe_nonneg hs hmc
      · simp [hα, informationDrift, hr.not_gt]
      · exact integral_informationDrift_mul hW hN hi (hr.trans_le (min_le_left _ _)) hsτ
  have hvar : ∫ ω, U ω * U ω ∂P = δ := by
    have h (ω : Ω) : U ω * U ω = W δ ω * W δ ω - 2 * (W δ ω * A ω) + A ω * A ω := by
      rw [hU]; ring
    simp_rw [h]
    have h1 : Integrable (fun ω ↦ W δ ω * W δ ω - 2 * (W δ ω * A ω)) P :=
      (integrable_fun_mul (hWi δ) (hWi δ)).sub ((integrable_fun_mul (hWi δ) hAi).const_mul 2)
    rw [integral_add h1 (integrable_fun_mul hAi hAi), integral_sub
      (integrable_fun_mul (hWi δ) (hWi δ)) ((integrable_fun_mul (hWi δ) hAi).const_mul 2),
      integral_const_mul, hAA, integral_eval_mul_eval hW, min_self]
    ring
  refine ⟨⟨hUi.aestronglyMeasurable.aemeasurable, ?_⟩,
    hUL.indepFun_of_covariance_eq_zero ?_⟩
  · have hV : Var[U; P] = δ := by
      rw [variance_of_integral_eq_zero hUi.aestronglyMeasurable.aemeasurable hU0, ← hvar]
      simp only [sq]
    rw [hUL.fst.map_eq_gaussianReal, hU0, hV, Real.toNNReal_coe]
  · rw [covariance_eq_sub hUi hLi, hU0, zero_mul, sub_zero, ← hcov]
    simp only [Pi.mul_apply, mul_comm]

include hW hWm hWc hNm hN hi in
private lemma ae_integrableOn_core (δ : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ informationDrift W (fun ω ↦ W τ ω + N ω) τ v s ω) (Ioc 0 δ)
      timeMeasure := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  exact ae_integrableOn_process (measurable_informationDrift hWm hWc ((hWm τ).add hNm) τ v)
    (lintegral_norm_informationDrift_ne_top hW hN hi δ)

end Core

/-! ### The relative entropy of a Gaussian signal -/

private lemma log_gaussianPDFReal {a : ℝ≥0} (ha : a ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal 0 a x)
      = -(Real.log (2 * Real.pi) + Real.log a) / 2 - x ^ 2 / (2 * a) := by
  have ha' : (0 : ℝ) < a := by positivity
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_mul (by positivity) ha'.ne']
  ring

/-- If `L = f(X) + M` with `M ~ N(0, a)` independent of `X` and `L ~ N(0, c)`, then the relative
entropy of the joint law of `(X, L)` with respect to the product of its marginals is
`½ log(c/a)`. -/
private theorem klDiv_map_prodMk_add_gaussian [IsProbabilityMeasure P] {E : Type*}
    [MeasurableSpace E] {X : Ω → E} (hX : Measurable X) {f : E → ℝ} (hf : Measurable f)
    {M L : Ω → ℝ} (hM : Measurable M) (hL : ∀ ω, L ω = f (X ω) + M ω) (hXM : IndepFun X M P)
    {a c : ℝ≥0} (ha : a ≠ 0) (hc : c ≠ 0) (hMl : HasLaw M (gaussianReal 0 a) P)
    (hLl : HasLaw L (gaussianReal 0 c) P) :
    klDiv (P.map fun ω ↦ (X ω, L ω)) ((P.map X).prod (P.map L))
      = ENNReal.ofReal (1 / 2 * Real.log (c / a)) := by
  have hLm : Measurable L := by
    rw [show L = fun ω ↦ f (X ω) + M ω from funext hL]
    exact (hf.comp hX).add hM
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  set μ := P.map X with hμ
  have ha' : (0 : ℝ) < a := by positivity
  have hc' : (0 : ℝ) < c := by positivity
  let r : E × ℝ → ℝ := fun p ↦ gaussianPDFReal 0 a (p.2 - f p.1) / gaussianPDFReal 0 c p.2
  have hrm : Measurable r :=
    ((measurable_gaussianPDFReal 0 a).comp (measurable_snd.sub (hf.comp measurable_fst))).div
      ((measurable_gaussianPDFReal 0 c).comp measurable_snd)
  have hr0 (p : E × ℝ) : 0 < r p :=
    div_pos (gaussianPDFReal_pos 0 a _ ha) (gaussianPDFReal_pos 0 c _ hc)
  -- the density of the joint law
  have hJ : P.map (fun ω ↦ (X ω, L ω))
      = (μ.prod (gaussianReal 0 c)).withDensity fun p ↦ ENNReal.ofReal (r p) := by
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    have h1 : ∫⁻ p, g p ∂(P.map fun ω ↦ (X ω, L ω))
        = ∫⁻ p, g (p.1, f p.1 + p.2) ∂(μ.prod (gaussianReal 0 a)) := by
      rw [lintegral_map hg (hX.prodMk hLm), ← hMl.map_eq,
        ← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hM.aemeasurable).1 hXM,
        lintegral_map (by fun_prop) (hX.prodMk hM)]
      simp only [hL]
    rw [h1, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
      lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    rw [gaussianReal_of_var_ne_zero _ ha, gaussianReal_of_var_ne_zero _ hc,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 a) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 c) (by fun_prop),
      ← lintegral_sub_right_eq_self _ (f x)]
    refine lintegral_congr fun l ↦ ?_
    simp only [Pi.mul_apply, add_sub_cancel, ← mul_assoc]
    congr 1
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    exact (mul_div_cancel₀ _ (gaussianPDFReal_pos 0 c l hc).ne').symm
  -- the log likelihood ratio
  let F : E × ℝ → ℝ := fun p ↦
    1 / 2 * Real.log (c / a) - (p.2 - f p.1) ^ 2 / (2 * a) + p.2 ^ 2 / (2 * c)
  have hFr (p : E × ℝ) : Real.log (r p) = F p := by
    simp only [r, F]
    rw [Real.log_div (gaussianPDFReal_pos 0 a _ ha).ne' (gaussianPDFReal_pos 0 c _ hc).ne',
      log_gaussianPDFReal ha, log_gaussianPDFReal hc, Real.log_div hc'.ne' ha'.ne']
    ring
  have hac : P.map (fun ω ↦ (X ω, L ω)) ≪ μ.prod (gaussianReal 0 c) := by
    rw [hJ]; exact withDensity_absolutelyContinuous _ _
  have hllr : llr (P.map fun ω ↦ (X ω, L ω)) (μ.prod (gaussianReal 0 c))
      =ᵐ[P.map fun ω ↦ (X ω, L ω)] F := by
    refine hac.ae_le ?_
    have h := Measure.rnDeriv_withDensity (μ.prod (gaussianReal 0 c)) hrm.ennreal_ofReal
    rw [← hJ] at h
    filter_upwards [h] with p hp
    rw [llr_def]
    simp only [hp, ENNReal.toReal_ofReal (hr0 p).le, hFr]
  have hFm : Measurable F := by fun_prop
  have hM2 : Integrable (fun ω ↦ M ω ^ 2) P := hMl.hasGaussianLaw.memLp_two.integrable_sq
  have hL2 : Integrable (fun ω ↦ L ω ^ 2) P := hLl.hasGaussianLaw.memLp_two.integrable_sq
  have hsq {V : Ω → ℝ} {b : ℝ≥0} (hV : HasLaw V (gaussianReal 0 b) P) :
      ∫ ω, V ω ^ 2 ∂P = b := by
    have h := hV.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    simp only [Function.comp_def] at h
    rw [h, integral_sq_gaussianReal]
  have hFω (ω : Ω) : F (X ω, L ω)
      = 1 / 2 * Real.log (c / a) - M ω ^ 2 / (2 * a) + L ω ^ 2 / (2 * c) := by
    simp only [F]
    rw [show L ω - f (X ω) = M ω by rw [hL]; ring]
  have hi1 : Integrable (fun ω ↦ 1 / 2 * Real.log (c / a) - M ω ^ 2 / (2 * a)) P :=
    (integrable_const (1 / 2 * Real.log (c / a))).sub (hM2.div_const (2 * (a : ℝ)))
  have hi2 := hL2.div_const (2 * (c : ℝ))
  have hFi : Integrable F (P.map fun ω ↦ (X ω, L ω)) := by
    rw [integrable_map_measure hFm.aestronglyMeasurable (hX.prodMk hLm).aemeasurable]
    exact (hi1.add hi2).congr (ae_of_all _ fun ω ↦ (hFω ω).symm)
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, L ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hLm).aemeasurable).2 inferInstance
  rw [hLl.map_eq, klDiv_of_ac_of_integrable hac (hFi.congr hllr.symm), integral_congr_ae hllr,
    integral_map (hX.prodMk hLm).aemeasurable hFm.aestronglyMeasurable]
  simp_rw [hFω]
  rw [integral_add hi1 hi2, integral_sub (integrable_const _) (hM2.div_const _), integral_div,
    integral_div, hsq hMl, hsq hLl, integral_const]
  congr 1
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-! ### The theorems -/

namespace IsNoisySignal

variable {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {L : Ω → ℝ} {T v : ℝ≥0}

/-- **The exact future value.** `B_T` itself is a noisy signal of `B_T`, with noise variance
`0`. -/
theorem of_eval [IsProbabilityMeasure P] (hB : ∀ t, Measurable (B t)) (T : ℝ≥0) :
    IsNoisySignal B 𝓕 P (B T) T 0 where
  measurable := hB T
  hasLaw := ⟨by fun_prop, by simp⟩
  indep := by
    simp only [sub_self, MeasurableSpace.comap_const]
    exact indep_bot_left _

variable (h : IsNoisySignal B 𝓕 P L T v) (hB : IsFilteredPreBrownian B 𝓕 P)
  (hBc : ∀ ω, Continuous fun t ↦ B t ω)

include h hB in
/-- The Brownian motion restarted at `s` and the noise are together independent of `𝓕 s`, and
independent of each other. -/
private lemma indep_restart (s : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω u ↦ B (s + u) ω - B s ω) inferInstance
        ⊔ MeasurableSpace.comap (fun ω ↦ L ω - B T ω) inferInstance) (𝓕 s) P ∧
      IndepFun (fun ω u ↦ B (s + u) ω - B s ω) (fun ω ↦ L ω - B T ω) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm (t : ℝ≥0) : Measurable[⨆ t, 𝓕 t] (B t) :=
    (hB.stronglyAdapted t).measurable.mono (le_iSup (fun t ↦ 𝓕 t) t) le_rfl
  have hW : MeasurableSpace.comap (fun ω u ↦ B (s + u) ω - B s ω) inferInstance ≤ ⨆ t, 𝓕 t := by
    refine Measurable.comap_le ?_
    let : MeasurableSpace Ω := ⨆ t, 𝓕 t
    exact Measurable.of_eval fun u ↦ (hm (s + u)).sub (hm s)
  have hle : ⨆ t, 𝓕 t ≤ mΩ := iSup_le 𝓕.le
  have hN : MeasurableSpace.comap (fun ω ↦ L ω - B T ω) inferInstance ≤ mΩ :=
    (h.measurable.sub ((hm T).mono hle le_rfl)).comap_le
  exact ⟨indep_sup_of_indep_sup (hW.trans hle) hN (𝓕.le s) (hB.indep_randomShift s)
      (indep_of_indep_of_le_right h.indep (sup_le hW (le_iSup (fun t ↦ 𝓕 t) s))),
    ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right h.indep hW)).symm⟩

/-- The signal seen from the time `s`: the increment of the Brownian motion to `T` and the
noise. -/
private lemma restart_add_noise (B : ℝ≥0 → Ω → ℝ) (L : Ω → ℝ) (T s : ℝ≥0) (ω : Ω) :
    (B (s + (T - s)) ω - B s ω) + (L ω - B T ω) = L ω - B (min s T) ω := by
  rcases le_total s T with hs | hs
  · rw [add_tsub_cancel_of_le hs, min_eq_left hs]; ring
  · rw [tsub_eq_zero_of_le hs, add_zero, min_eq_right hs]; ring

private lemma informationDrift_add (B : ℝ≥0 → Ω → ℝ) (L : Ω → ℝ) (T v s r : ℝ≥0) (ω : Ω) :
    informationDrift B L T v (s + r) ω
      = informationDrift (fun u ω ↦ B (s + u) ω - B s ω)
          (fun ω ↦ (B (s + (T - s)) ω - B s ω) + (L ω - B T ω)) (T - s) v r ω := by
  unfold informationDrift
  simp only [restart_add_noise, lt_tsub_iff_left]
  split_ifs with hr
  · have hs : s ≤ T := le_self_add.trans hr.le
    rw [min_eq_left hs, NNReal.coe_sub hs, NNReal.coe_add]
    congr 1 <;> ring
  · rfl

include h hB in
/-- The whole Brownian path is independent of the noise. -/
private lemma indepFun_path_noise : IndepFun (fun ω u ↦ B u ω) (fun ω ↦ L ω - B T ω) P := by
  refine ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right h.indep ?_)).symm
  refine Measurable.comap_le ?_
  let : MeasurableSpace Ω := ⨆ t, 𝓕 t
  exact Measurable.of_eval fun u ↦
    (hB.stronglyAdapted u).measurable.mono (le_iSup (fun t ↦ 𝓕 t) u) le_rfl

include h hB in
/-- **The size of the drift**: `E[α_s²] = 1/(T + v − s)` before `T`. -/
theorem integral_sq_informationDrift {s : ℝ≥0} (hs : s < T) :
    ∫ ω, informationDrift B L T v s ω ^ 2 ∂P = ((T : ℝ) + v - s)⁻¹ := by
  simpa using integral_sq_informationDrift_core hB.toIsPreBrownianReal h.hasLaw
    (h.indepFun_path_noise hB) hs

include h hB in
/-- **The information formula.** Half the mean of the integrated square of the drift is
`½ log((T + v)/(T + v − t))` for `t ≤ T`, `t < T + v`. -/
theorem half_integral_sq_informationDrift {t : ℝ≥0} (htT : t ≤ T) (ht : t < T + v) :
    1 / 2 * ∫ s in Ioc 0 t, ∫ ω, informationDrift B L T v s ω ^ 2 ∂P ∂timeMeasure
      = 1 / 2 * Real.log (((T : ℝ) + v) / ((T : ℝ) + v - t)) := by
  have ht' : (t : ℝ) < (T : ℝ) + v := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  rw [setIntegral_eq_intervalIntegral (T := T) (k := fun x ↦ ((T : ℝ) + v - x)⁻¹)
    (fun s hs ↦ by simp [informationDrift, hs.not_gt])
    (fun s hs ↦ h.integral_sq_informationDrift hB (hs.trans_le (min_le_left _ _))),
    min_eq_right htT, integral_inv_sub ht0 ht', Real.log_div (by linarith) (by linarith)]

include h hB hBc in
private lemma ae_integrableOn_informationDrift (t : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ informationDrift B L T v s ω) (Ioc 0 t) timeMeasure := by
  have hBm (t : ℝ≥0) : Measurable (B t) := ((hB.stronglyAdapted t).mono (𝓕.le t)).measurable
  simpa using ae_integrableOn_core (τ := T) hB.toIsPreBrownianReal hBm hBc
    (h.measurable.sub (hBm T)) h.hasLaw (h.indepFun_path_noise hB) t

include h hB hBc in
/-- Almost every path of the process without its drift is continuous. -/
theorem ae_continuous_sub_driftPath :
    ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω - driftPath (informationDrift B L T v) t ω := by
  filter_upwards [h.ae_integrableOn_informationDrift hB hBc T] with ω hω
  refine (hBc ω).sub (continuous_driftPath_of_integrableOn fun t ↦ ?_)
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := Ioc 0 T ∩ Ioc 0 t)
    (hω.mono_set inter_subset_left) measurableSet_Ioc fun s hs ↦
      ite_eq_right fun hsT ↦ hs.2 ⟨⟨hs.1.1, hsT.le⟩, hs.1⟩

include h hB hBc in
/-- The increments of the process without its drift: their law, and their independence of what an
observer of `𝓕` and of the signal knows. -/
private lemma hasLaw_indep_increment {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ (B t ω - driftPath (informationDrift B L T v) t ω)
        - (B s ω - driftPath (informationDrift B L T v) s ω)) (gaussianReal 0 (t - s)) P ∧
      Indep (MeasurableSpace.comap (fun ω ↦ (B t ω - driftPath (informationDrift B L T v) t ω)
        - (B s ω - driftPath (informationDrift B L T v) s ω)) inferInstance)
        (𝓕 s ⊔ MeasurableSpace.comap L inferInstance) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBm (t : ℝ≥0) : Measurable (B t) := ((hB.stronglyAdapted t).mono (𝓕.le t)).measurable
  let W : ℝ≥0 → Ω → ℝ := fun u ω ↦ B (s + u) ω - B s ω
  let N : Ω → ℝ := fun ω ↦ L ω - B T ω
  have hWm (u : ℝ≥0) : Measurable (W u) := (hBm _).sub (hBm _)
  have hWc (ω : Ω) : Continuous fun u ↦ W u ω :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hNm : Measurable N := h.measurable.sub (hBm T)
  obtain ⟨hind, hWN⟩ := h.indep_restart hB s
  let V : Ω → ℝ := fun ω ↦ W (T - s) ω + N ω
  let U : Ω → ℝ := fun ω ↦ W (t - s) ω - driftPath (informationDrift W V (T - s) v) (t - s) ω
  obtain ⟨hU, hUV⟩ : HasLaw U (gaussianReal 0 (t - s)) P ∧ IndepFun U V P :=
    hasLaw_indepFun_core (hB.toIsPreBrownianReal.shift s) hWm hWc hNm h.hasLaw hWN (t - s)
  -- the increment is the value at `t - s` of the process restarted at `s`
  have hUae : U =ᵐ[P] fun ω ↦ (B t ω - driftPath (informationDrift B L T v) t ω)
      - (B s ω - driftPath (informationDrift B L T v) s ω) := by
    filter_upwards [h.ae_integrableOn_informationDrift hB hBc t] with ω hω
    have h1 := setIntegral_timeMeasure_add_left (r := s) (t := t - s)
      (f := fun r ↦ informationDrift B L T v r ω) (by rwa [add_tsub_cancel_of_le hst])
    simp only [informationDrift_add, add_tsub_cancel_of_le hst] at h1
    simp only [U, W, V, N, driftPath, add_tsub_cancel_of_le hst] at h1 ⊢
    rw [h1]
    ring
  refine ⟨hU.congr hUae.symm, indep_comap_of_ae_eq hUae ?_⟩
  have hVle : MeasurableSpace.comap V inferInstance ≤ mΩ := ((hWm _).add hNm).comap_le
  have hWNle : MeasurableSpace.comap (fun ω u ↦ B (s + u) ω - B s ω) inferInstance
      ⊔ MeasurableSpace.comap (fun ω ↦ L ω - B T ω) inferInstance ≤ mΩ :=
    sup_le (Measurable.of_eval hWm).comap_le hNm.comap_le
  -- the σ-algebra of the restarted motion and the noise
  set H : MeasurableSpace Ω := MeasurableSpace.comap (fun ω u ↦ B (s + u) ω - B s ω) inferInstance
    ⊔ MeasurableSpace.comap (fun ω ↦ L ω - B T ω) inferInstance with hH
  have hWH (u : ℝ≥0) : Measurable[H] (W u) :=
    ((measurable_pi_apply u).comp (comap_measurable fun ω u ↦ B (s + u) ω - B s ω)).mono
      le_sup_left le_rfl
  have hNH : Measurable[H] N := (comap_measurable _).mono le_sup_right le_rfl
  have hVH : Measurable[H] V := (hWH _).add hNH
  have hUH : Measurable[H] U := by
    refine (hWH _).sub ?_
    unfold driftPath
    simp_rw [informationDrift_eq]
    exact measurable_setIntegral_mul (fun u ↦ hVH.sub (hWH u))
      (fun ω ↦ continuous_const.sub (hWc ω)) (measurable_signalGain _ _) _
  have hUVs : Indep (MeasurableSpace.comap V inferInstance ⊔ 𝓕 s)
      (MeasurableSpace.comap U inferInstance) P := by
    refine indep_sup_of_indep_sup hVle (𝓕.le s) (hUH.comap_le.trans hWNle)
      ((IndepFun_iff_Indep _ _ _).1 hUV.symm) ?_
    exact (indep_of_indep_of_le_left hind (sup_le hVH.comap_le hUH.comap_le)).symm
  refine (indep_of_indep_of_le_left hUVs (sup_le le_sup_right ?_)).symm
  -- the signal is `V` plus a value of the Brownian motion known at `s`
  have hL : L = fun ω ↦ V ω + B (min s T) ω := by
    funext ω
    have := restart_add_noise B L T s ω
    simp only [V, W, N]
    linarith
  refine Measurable.comap_le ?_
  rw [hL]
  exact ((comap_measurable V).mono le_sup_left le_rfl).add
    (((hB.stronglyAdapted _).mono (𝓕.mono (min_le_left s T))).measurable.mono le_sup_right le_rfl)

include h hB hBc in
/-- **The drift from initial information.** Let `L` be a noisy signal of the future value `B_T` of
a Brownian motion on the filtration `𝓕`. For an observer who knows `L` from the start, on the
filtration `𝓕 ∨ σ(L)`, the process `B_t − ∫₀ᵗ α_s ds` with the drift `α_s = (L − B_s)/(T + v − s)`
before `T` is a Brownian motion. It is one on all of `[0, ∞)`, also for the exact value
`L = B_T`, where the drift is unbounded near `T`. -/
theorem isFilteredPreBrownian_sub_driftPath :
    IsFilteredPreBrownian (fun t ω ↦ B t ω - driftPath (informationDrift B L T v) t ω)
      (𝓕 ⊔ Filtration.const ℝ≥0 (MeasurableSpace.comap L inferInstance) h.measurable.comap_le)
      P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBm (t : ℝ≥0) : Measurable (B t) := ((hB.stronglyAdapted t).mono (𝓕.le t)).measurable
  set 𝒢 := 𝓕 ⊔ Filtration.const ℝ≥0 (MeasurableSpace.comap L inferInstance) h.measurable.comap_le
  have hBG {s t : ℝ≥0} (hst : s ≤ t) : Measurable[𝒢 t] (B s) :=
    ((hB.stronglyAdapted s).mono (𝓕.mono hst)).measurable.mono
      (show 𝓕 t ≤ 𝓕 t ⊔ _ from le_sup_left) le_rfl
  have hLG (t : ℝ≥0) : Measurable[𝒢 t] L :=
    (comap_measurable L).mono (show _ ≤ 𝓕 t ⊔ _ from le_sup_right) le_rfl
  have hadapted (t : ℝ≥0) :
      Measurable[𝒢 t] fun ω ↦ B t ω - driftPath (informationDrift B L T v) t ω := by
    refine (hBG le_rfl).sub ?_
    have h1 : driftPath (informationDrift B L T v) t = fun ω ↦
        ∫ s in Ioc 0 t, signalGain T v s * (L ω - B (min s t) ω) ∂timeMeasure :=
      funext fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [informationDrift_eq, min_eq_left hs.2]
    rw [h1]
    exact measurable_setIntegral_mul (fun s ↦ (hLG t).sub (hBG (min_le_right s t)))
      (fun ω ↦ continuous_const.sub ((hBc ω).comp (by fun_prop))) (measurable_signalGain T v) t
  have hind (s t : ℝ≥0) (hst : s ≤ t) := (h.hasLaw_indep_increment hB hBc hst).2
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t ↦ ?_)
    (hasIndepIncrements_of_indep_past 𝒢 hadapted hind), fun t ↦ (hadapted t).stronglyMeasurable,
    hind⟩
  refine (by simpa using (h.hasLaw_indep_increment hB hBc (zero_le (a := t))).1 :
    HasLaw _ (gaussianReal 0 t) P).congr ?_
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  simp [hω, driftPath_zero]

include h hB hBc in
/-- The Brownian motion of the informed observer is independent of the signal. -/
theorem indepFun_sub_driftPath_signal :
    IndepFun (fun ω t ↦ B t ω - driftPath (informationDrift B L T v) t ω) L P := by
  have h1 := (h.isFilteredPreBrownian_sub_driftPath hB hBc).indep_randomShift 0
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_comap_of_ae_eq ?_ h1)
    (show _ ≤ 𝓕 0 ⊔ _ from le_sup_right)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  funext t
  simp [randomShift, hω, driftPath_zero]

include h hB in
/-- **The mutual information.** The relative entropy of the joint law of the Brownian path up to
`t` and the signal, with respect to the product of their laws, is half the mean of the integrated
square of the drift, for `t ≤ T` and `t < T + v`. By `half_integral_sq_informationDrift` it is
`½ log((T + v)/(T + v − t))`. -/
theorem klDiv_path_signal {t : ℝ≥0} (htT : t ≤ T) (ht : t < T + v) :
    klDiv (P.map fun ω ↦ ((fun u : Iic t ↦ B u ω), L ω))
        ((P.map fun ω (u : Iic t) ↦ B u ω).prod (P.map L))
      = ENNReal.ofReal
        (1 / 2 * ∫ s in Ioc 0 t, ∫ ω, informationDrift B L T v s ω ^ 2 ∂P ∂timeMeasure) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBm (t : ℝ≥0) : Measurable (B t) := ((hB.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hNm : Measurable fun ω ↦ L ω - B T ω := h.measurable.sub (hBm T)
  obtain ⟨hind, hWN⟩ := h.indep_restart hB t
  have hX : Measurable[𝓕 t] fun ω (u : Iic t) ↦ B u ω := by
    let : MeasurableSpace Ω := 𝓕 t
    exact Measurable.of_eval fun u ↦ ((hB.stronglyAdapted u).mono (𝓕.mono u.2)).measurable
  -- what is left of the signal after `t`
  let M : Ω → ℝ := fun ω ↦ (B (t + (T - t)) ω - B t ω) + (L ω - B T ω)
  have hM (ω : Ω) : M ω = L ω - B t ω := by
    simpa only [min_eq_left htT] using restart_add_noise B L T t ω
  have hMm : Measurable M := ((hBm _).sub (hBm _)).add hNm
  have hMl : HasLaw M (gaussianReal 0 ((T - t) + v)) P := by
    refine ⟨hMm.aemeasurable, ?_⟩
    have hWN' : IndepFun (fun ω ↦ B (t + (T - t)) ω - B t ω) (fun ω ↦ L ω - B T ω) P :=
      hWN.comp (measurable_pi_apply (T - t)) measurable_id
    simpa using! gaussianReal_add_gaussianReal_of_indepFun hWN'
      ((hB.toIsPreBrownianReal.shift t).hasLaw_eval (T - t)) h.hasLaw
  have hLl : HasLaw L (gaussianReal 0 (T + v)) P := by
    refine ⟨h.measurable.aemeasurable, ?_⟩
    have hBN : IndepFun (B T) (fun ω ↦ L ω - B T ω) P :=
      (h.indepFun_path_noise hB).comp (measurable_pi_apply T) measurable_id
    have h1 := gaussianReal_add_gaussianReal_of_indepFun hBN (hB.hasLaw_eval T) h.hasLaw
    rwa [show (B T + fun ω ↦ L ω - B T ω) = L by funext ω; simp, add_zero] at h1
  have hXM : IndepFun (fun ω (u : Iic t) ↦ B u ω) M P := by
    refine ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hind hX.comap_le) (Measurable.comap_le ?_))).symm
    exact (((measurable_pi_apply (T - t)).comp
      (comap_measurable fun ω u ↦ B (t + u) ω - B t ω)).mono le_sup_left le_rfl).add
      ((comap_measurable fun ω ↦ L ω - B T ω).mono le_sup_right le_rfl)
  have ha : (T - t) + v ≠ 0 := by
    rw [tsub_add_eq_add_tsub htT]
    exact (tsub_pos_of_lt ht).ne'
  have hc : T + v ≠ 0 := (zero_le.trans_lt ht).ne'
  rw [klDiv_map_prodMk_add_gaussian (hX.mono (𝓕.le t) le_rfl)
    (f := fun w ↦ w ⟨t, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) hMm
    (fun ω ↦ by rw [hM]; ring) hXM ha hc hMl hLl,
    h.half_integral_sq_informationDrift hB htT ht]
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_sub htT, sub_add_eq_add_sub]

end IsNoisySignal

end MathFinLib

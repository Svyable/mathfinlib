/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.RoughVariancePositivity
public import MathFinLib.Probability.Analysis.MomentWeakLimit
public import MathFinLib.Probability.Brownian.Ito.Filtered.EnlargedRepresentation
public import MathFinLib.Probability.Brownian.SDE.FractionalLocalItoResolvent
public import MathFinLib.Probability.Martingales.BracketCompensator
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Existence of the rough variance

For `0 < H < 1/2`, `0 ≤ v₀` and `0 ≤ κ θ` there are a probability space, a Brownian motion and a
continuous nonnegative process on `[0, T]` that solves

`V t = v₀ + ∫₀ᵗ K (t - s) κ (θ - V s) ds + ∫₀ᵗ K (t - s) ξ √(V s) dW s`

with the fractional kernel `K` of Hurst index `H`. The solution is weak: the space and the Brownian
motion are part of the conclusion. Nothing is said about uniqueness.

The cutoff solutions have tight laws. Along a weakly convergent subsequence, the resolved process
`L * (V - V 0) - ∫ κ (θ - V)` is a martingale with bracket `∫ ξ² V`. Doob's representation gives the
Brownian motion on an enlarged space, and the converse resolvent identity gives back the equation.

## Main results

* `exists_isVolterraSolution_roughVariance`: weak existence of a nonnegative rough variance.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Theorems 3.4 and 3.6.
* [O. El Euch and M. Rosenbaum, *The characteristic function of rough Heston
  models*][ElEuchRosenbaum2019].

## Tags

rough volatility, rough Heston, stochastic Volterra equation, weak existence, MSC 60H10, MSC 45D05,
JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurePreserving_sub_left_timeMeasure)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open MathFinLib.BracketCompensator (bracketProcess bracketProcess_eq bracketProcess_adapted
  condExp_sq_sub_bracket)
open MathFinLib.PointwiseBracket (bracketRep)
open MathFinLib.AdaptedDrift (driftPath)
open scoped NNReal ENNReal Topology BoundedContinuousFunction

/-! ### Paths on `[0, T]` -/

section Paths

variable {T : ℝ≥0}

/-- The time `s` cut to `[0, T]`. -/
private def clampT (T s : ℝ≥0) : Icc (0 : ℝ≥0) T := ⟨min s T, zero_le, min_le_right _ _⟩

private theorem continuous_clampT : Continuous (clampT T) :=
  (continuous_id.min continuous_const).subtype_mk _

private def cut (T s : ℝ≥0) : C(Icc (0 : ℝ≥0) T, Icc (0 : ℝ≥0) T) :=
  ⟨fun r ↦ ⟨min r.1 s, zero_le, (min_le_left _ _).trans r.2.2⟩,
    (continuous_subtype_val.min continuous_const).subtype_mk _⟩

/-- The path stopped at `s`. -/
private def stopPath (s : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : C(Icc (0 : ℝ≥0) T, ℝ) :=
  w.comp (cut T s)

private theorem continuous_stopPath (s : ℝ≥0) : Continuous (stopPath (T := T) s) :=
  ContinuousMap.continuous_precomp _

private theorem stopPath_stopPath {s t : ℝ≥0} (h : s ≤ t) (w : C(Icc (0 : ℝ≥0) T, ℝ)) :
    stopPath s (stopPath t w) = stopPath s w := by
  ext r
  change w _ = w _
  congr 1
  exact Subtype.ext (min_eq_left ((min_le_right _ _).trans h))

private theorem continuous_ext :
    Continuous fun p : C(Icc (0 : ℝ≥0) T, ℝ) × ℝ≥0 ↦ p.1 (clampT T p.2) :=
  continuous_eval.comp (continuous_fst.prodMk (continuous_clampT.comp continuous_snd))

private theorem ext_stopPath {s u : ℝ≥0} (h : u ≤ s) (w : C(Icc (0 : ℝ≥0) T, ℝ)) :
    stopPath s w (clampT T u) = w (clampT T u) := by
  change w _ = w _
  congr 1
  exact Subtype.ext (min_eq_left ((min_le_left _ _).trans h))

/-- The natural filtration of the coordinate process on `C([0, T], ℝ)`. -/
private def pathFiltration (T : ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace C(Icc (0 : ℝ≥0) T, ℝ)) where
  seq s := MeasurableSpace.comap (stopPath s) inferInstance
  mono' s t hst := by
    change MeasurableSpace.comap (stopPath s) inferInstance ≤
      MeasurableSpace.comap (stopPath t) inferInstance
    have h : stopPath (T := T) s = stopPath s ∘ stopPath t :=
      funext fun w ↦ (stopPath_stopPath hst w).symm
    conv_lhs => rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (continuous_stopPath s).measurable.comap_le
  le' s := (continuous_stopPath s).measurable.comap_le

private theorem measurable_stopPath_pathFiltration (s : ℝ≥0) :
    Measurable[pathFiltration T s] (stopPath (T := T) s) :=
  Measurable.of_comap_le le_rfl

/-- A continuous functional of the path up to `t` is `t`-measurable. -/
private theorem stronglyMeasurable_pathFiltration {s : ℝ≥0} {F : C(Icc (0 : ℝ≥0) T, ℝ) → ℝ}
    (hF : Measurable F) (h : ∀ w, F (stopPath s w) = F w) :
    StronglyMeasurable[pathFiltration T s] F := by
  have hF' : F = F ∘ stopPath s := funext fun w ↦ (h w).symm
  rw [hF']
  exact (hF.comp (measurable_stopPath_pathFiltration s)).stronglyMeasurable

/-- A parametric integral over a bounded time interval of a jointly continuous function is
continuous in the parameter. -/
private theorem continuous_setIntegral_Ioc {X : Type*} [TopologicalSpace X]
    [FrechetUrysohnSpace X] [T2Space X] (ν : Measure ℝ≥0) (t : ℝ≥0)
    [IsFiniteMeasure (ν.restrict (Ioc 0 t))] (G : X → ℝ≥0 → ℝ)
    (hG : Continuous (Function.uncurry G)) :
    Continuous fun x ↦ ∫ u in Ioc 0 t, G x u ∂ν := by
  refine continuous_iff_seqContinuous.2 fun x x₀ hx ↦ ?_
  obtain ⟨C, hC⟩ := ((hx.isCompact_insert_range).prod
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := t))).exists_bound_of_continuousOn hG.continuousOn
  have hGx (y : X) : Continuous (G y) := hG.comp (Continuous.prodMk_right y)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (hGx _).aestronglyMeasurable) (integrable_const C) (fun n ↦ ?_) (ae_of_all _ fun u ↦ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hC (x n, u) ⟨Or.inr (mem_range_self n), Ioc_subset_Icc_self hu⟩
  · exact ((hG.comp (continuous_id.prodMk continuous_const)).tendsto x₀).comp hx

end Paths

/-! ### Fourth moments of time integrals -/

private theorem lintegral_rpow_four_weighted_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {ν : Measure ℝ≥0} [SFinite ν] {w : ℝ≥0 → ℝ≥0∞} (hw : Measurable w)
    {F : ℝ≥0 → Ω → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) {C : ℝ≥0∞}
    (h : ∀ᵐ u ∂ν, ∫⁻ ω, F u ω ^ (4 : ℝ) ∂μ ≤ C) :
    ∫⁻ ω, (∫⁻ u, w u * F u ω ∂ν) ^ (4 : ℝ) ∂μ ≤ (∫⁻ u, w u ∂ν) ^ (4 : ℝ) * C := by
  set m := ∫⁻ u, w u ∂ν with hm
  have hF4 : Measurable fun p : Ω × ℝ≥0 ↦ w p.2 * F p.2 p.1 ^ (4 : ℝ) :=
    (hw.comp measurable_snd).mul ((hF.comp measurable_swap).pow_const _)
  have h1 (ω : Ω) : (∫⁻ u, w u * F u ω ∂ν) ^ (4 : ℝ) ≤
      m ^ (3 : ℝ) * ∫⁻ u, w u * F u ω ^ (4 : ℝ) ∂ν := by
    have h := rpow_lintegral_mul_le (ν := ν) hw
      (hF.comp (measurable_id.prodMk measurable_const) : Measurable fun u ↦ F u ω)
      (q := 4) (by norm_num)
    norm_num only at h ⊢
    exact h
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul _ hF4.lintegral_prod_right',
    lintegral_lintegral_swap hF4.aemeasurable]
  have h2 : ∫⁻ u, ∫⁻ ω, w u * F u ω ^ (4 : ℝ) ∂μ ∂ν ≤ m * C := by
    rw [hm, ← lintegral_mul_const _ hw]
    refine lintegral_mono_ae (h.mono fun u hu ↦ ?_)
    have hm : Measurable fun ω ↦ F u ω ^ (4 : ℝ) :=
      (hF.comp (measurable_prodMk_left (x := u))).pow_const _
    rw [lintegral_const_mul (w u) hm]
    exact mul_le_mul' le_rfl hu
  refine (mul_le_mul' le_rfl h2).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  rw [show (4 : ℝ) = 3 + 1 by norm_num,
    ENNReal.rpow_add_of_nonneg _ _ (by norm_num) zero_le_one, ENNReal.rpow_one]

/-! ### Testing a martingale on cylinder functions -/

private theorem setIntegral_preimage_eq_zero {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [HasOuterApproxClosed E] {ν : Measure E} {c : E → E} (hc : Continuous c)
    {h : E → ℝ} (hh : Integrable h ν) (h0 : ∀ g : E →ᵇ ℝ, ∫ w, g (c w) * h w ∂ν = 0)
    {S : Set E} (hS : MeasurableSet S) : ∫ w in c ⁻¹' S, h w ∂ν = 0 := by
  have hfin {k : E → ℝ} (hk : Integrable k ν) :
      IsFiniteMeasure ((ν.withDensity fun w ↦ ENNReal.ofReal (k w)).map c) := by
    have := isFiniteMeasure_withDensity_ofReal hk.2
    infer_instance
  have := hfin hh
  have : IsFiniteMeasure ((ν.withDensity fun w ↦ ENNReal.ofReal (-h w)).map c) := hfin hh.neg
  have hint {k : E → ℝ} (hk : Integrable k ν) (g : E →ᵇ ℝ) :
      ∫ x, g x ∂(ν.withDensity fun w ↦ ENNReal.ofReal (k w)).map c =
        ∫ w, max (k w) 0 * g (c w) ∂ν := by
    rw [integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hk.1.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have hi {k : E → ℝ} (hk : Integrable k ν) (g : E →ᵇ ℝ) :
      Integrable (fun w ↦ max (k w) 0 * g (c w)) ν :=
    hk.pos_part.mul_bdd (g.continuous.comp hc).aestronglyMeasurable
      (ae_of_all _ fun w ↦ g.norm_coe_le_norm _)
  have heq : (ν.withDensity fun w ↦ ENNReal.ofReal (h w)).map c =
      (ν.withDensity fun w ↦ ENNReal.ofReal (-h w)).map c := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    have hn : Integrable (fun w ↦ max (-h w) 0 * g (c w)) ν := hi hh.neg g
    have hp : Integrable (fun w ↦ max (h w) 0 * g (c w)) ν := hi hh g
    rw [hint hh, hint (k := fun w ↦ -h w) hh.neg, ← sub_eq_zero, ← integral_sub hp hn]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_)) (h0 g)
    change max (h w) 0 * g (c w) - max (-h w) 0 * g (c w) = g (c w) * h w
    rw [← sub_mul, max_comm (h w), max_comm (-h w)]
    rcases le_total 0 (h w) with hw | hw
    · rw [max_eq_right hw, max_eq_left (neg_nonpos.2 hw), sub_zero, mul_comm]
    · rw [max_eq_left hw, max_eq_right (neg_nonneg.2 hw), zero_sub, neg_neg, mul_comm]
  have h1 := congrArg (fun m : Measure E ↦ m S) heq
  simp only [Measure.map_apply hc.measurable hS, withDensity_apply _ (hS.preimage hc.measurable)]
    at h1
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh.restrict, h1, sub_self]

private theorem martingale_of_forall_integral_eq {T : ℝ≥0}
    {ν : Measure C(Icc (0 : ℝ≥0) T, ℝ)} [IsFiniteMeasure ν]
    {M : ℝ≥0 → C(Icc (0 : ℝ≥0) T, ℝ) → ℝ}
    (hM : StronglyAdapted (pathFiltration T) M) (hi : ∀ t, Integrable (M t) ν)
    (hT : ∀ t, M t = M (min t T))
    (h0 : ∀ s t, s ≤ t → t ≤ T → ∀ g : C(Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ,
      ∫ w, g (stopPath s w) * (M t w - M s w) ∂ν = 0) :
    Martingale M (pathFiltration T) ν := by
  refine ⟨hM, fun i j hij ↦ ?_⟩
  rcases le_total T i with hTi | hiT
  · have he : M j = M i := by
      rw [hT j, hT i, min_eq_right hTi, min_eq_right (hTi.trans hij)]
    rw [he, condExp_of_stronglyMeasurable ((pathFiltration T).le i) (hM i) (hi i)]
  have hj : i ≤ min j T := le_min hij hiT
  rw [hT j]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration T).le i) (hi _)
    (fun s _ _ ↦ (hi i).integrableOn) (fun s hs _ ↦ ?_) (hM i).aestronglyMeasurable
  obtain ⟨S, hS, rfl⟩ := hs
  have h := setIntegral_preimage_eq_zero (continuous_stopPath i) ((hi (min j T)).sub (hi i))
    (h0 i (min j T) hj (min_le_right _ _)) hS
  rw [integral_sub' (hi (min j T)).integrableOn (hi i).integrableOn, sub_eq_zero] at h
  exact h.symm

/-! ### Existence -/

/-- Integrals against a bounded `m`-measurable factor see only the conditional expectation. -/
private theorem integral_mul_eq_of_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {Z Y Y' : Ω → ℝ}
    (hZ : StronglyMeasurable[m] Z) {C : ℝ} (hC : ∀ ω, ‖Z ω‖ ≤ C) (hY : Integrable Y μ)
    (h : μ[Y | m] =ᵐ[μ] Y') : ∫ ω, Z ω * Y ω ∂μ = ∫ ω, Z ω * Y' ω ∂μ := by
  rw [← integral_condExp hm (f := fun ω ↦ Z ω * Y ω)]
  refine integral_congr_ae ?_
  have h' : μ[fun ω ↦ Z ω * Y ω | m] =ᵐ[μ] fun ω ↦ Z ω * μ[Y | m] ω :=
    condExp_stronglyMeasurable_mul_of_bound hm hZ hY C (ae_of_all _ hC)
  filter_upwards [h', h] with ω h1 h2
  rw [h1, h2]

/-- **Weak existence of the rough variance.** For `0 < H < 1/2`, a nonnegative start and
`0 ≤ κ θ`, there are a probability space, a Brownian motion `B` and a solution on `[0, T]` of the
Volterra equation with the fractional kernel, drift `κ (θ - v)` and diffusion `ξ √v`. Almost surely
the solution is nonnegative at all times and starts at `v₀`, and its fourth moments are bounded. -/
theorem exists_isVolterraSolution_roughVariance {H : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2)
    (κ θ ξ v₀ : ℝ) (hv₀ : 0 ≤ v₀) (hκθ : 0 ≤ κ * θ) (T : ℝ≥0) :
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
  set L := fractionalResolventMeasure α with hL
  have hLfin (t : ℝ≥0) : IsFiniteMeasure (L.restrict (Ioc 0 t)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt (fractionalResolventMeasure_Icc_lt_top hα₁ t)⟩
  have htfin (t : ℝ≥0) : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  -- the cutoff solutions
  obtain ⟨Ω, _, Q, _, 𝓕, B, hB₀, hBc, -⟩ := exists_isBrownianFamily Unit
  have hB := hB₀.nullAugmentation
  obtain ⟨X, hX, hX0, hXm⟩ := exists_roughVarianceApprox_family hB hBc le_sup_right
    hH hH₂.le κ θ ξ v₀
  let δ (n : ℕ) : {δ : ℝ // 0 < δ} := ⟨1 / (n + 1), by positivity⟩
  have hδ1 (n : ℕ) : (δ n).1 ≤ 1 :=
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left n.cast_nonneg)
  have hδ0 : Tendsto (fun n ↦ (δ n).1) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M4, hM4, h4⟩ := hXm 4 (by norm_num) T
  obtain ⟨Mt, hMt, hmt⟩ := hXm (2 / H) ((le_div_iff₀ hH).2 (by linarith only [hH₂])) T
  obtain ⟨U, hU, htight⟩ := roughVarianceApprox_family_tight hB hBc hH hH₂.le κ θ ξ v₀
    (X := X) (T := T) (fun d ↦ hX d T) hMt hmt
  have hXadm (d) (s : ℝ≥0) : Measurable[(nullAugmentation 𝓕 Q) s] fun ω ↦ X d s ω () :=
    (measurable_pi_apply ()).comp ((hX d T).adapted s).measurable
  have hXmeas (d) (s : ℝ≥0) : Measurable fun ω ↦ X d s ω () :=
    (hXadm d s).mono ((nullAugmentation 𝓕 Q).le s) le_rfl
  have hXc (d) (ω : Ω) : Continuous fun s ↦ X d s ω () :=
    (continuous_apply ()).comp ((hX d T).continuous ω)
  have hXj (d) : Measurable (Function.uncurry fun s ω ↦ X d s ω ()) :=
    measurable_uncurry_of_continuous_of_measurable (hXc d) (hXmeas d)
  have hUm (d) : Measurable (U d) := ContinuousMap.measurable_iff_eval.2 fun r ↦ by
    simpa only [hU] using hXmeas d r.1
  have hUe (d) (ω : Ω) (s : ℝ≥0) : U d ω (clampT T s) = X d (min s T) ω () := hU _ _ _
  -- the laws and a weak limit
  let ν (n : ℕ) : ProbabilityMeasure C(Icc (0 : ℝ≥0) T, ℝ) :=
    ⟨Q.map (U (δ n)), ⟨by
      rw [Measure.map_apply (hUm _) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  have hcpt : IsCompact (closure (range ν)) := by
    refine isCompact_closure_of_isTightMeasureSet (htight.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨δ n, rfl⟩
  obtain ⟨ν₀, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  set P : Measure C(Icc (0 : ℝ≥0) T, ℝ) := (ν₀ : Measure C(Icc (0 : ℝ≥0) T, ℝ)) with hP
  -- the path functionals
  let Φ (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ :=
    (∫ u in Ioc 0 t, (w (clampT T (t - u)) - w (clampT T 0)) ∂L)
      - ∫ s in Ioc 0 t, κ * (θ - w (clampT T s)) ∂timeMeasure
  let A (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ :=
    ∫ s in Ioc 0 t, ξ ^ 2 * max (w (clampT T s)) 0 ∂timeMeasure
  have hec (w : C(Icc (0 : ℝ≥0) T, ℝ)) : Continuous fun s ↦ w (clampT T s) :=
    w.continuous.comp continuous_clampT
  have hΦc (t : ℝ≥0) : Continuous (Φ t) := by
    have := hLfin t
    have := htfin t
    refine (continuous_setIntegral_Ioc L t _ ?_).sub (continuous_setIntegral_Ioc timeMeasure t _ ?_)
    · exact (continuous_ext.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).sub
        (continuous_ext.comp (continuous_fst.prodMk continuous_const))
    · exact continuous_const.mul (continuous_const.sub continuous_ext)
  have hAc (t : ℝ≥0) : Continuous (A t) := by
    have := htfin t
    exact continuous_setIntegral_Ioc timeMeasure t _
      (continuous_const.mul (continuous_ext.max continuous_const))
  have hΦs {s t : ℝ≥0} (hts : t ≤ s) (w) : Φ t (stopPath s w) = Φ t w := by
    refine congrArg₂ (· - ·) (setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_)
      (setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_)
    · change stopPath s w (clampT T (t - u)) - stopPath s w (clampT T 0) = _
      rw [ext_stopPath (tsub_le_self.trans hts), ext_stopPath zero_le]
    · change κ * (θ - stopPath s w (clampT T r)) = _
      rw [ext_stopPath (hr.2.trans hts)]
  have hAs {s t : ℝ≥0} (hts : t ≤ s) (w) : A t (stopPath s w) = A t w := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    change ξ ^ 2 * max (stopPath s w (clampT T r)) 0 = _
    rw [ext_stopPath (hr.2.trans hts)]
  -- pre-limit: the resolved process is an Itô integral plus a small drift
  let σ (d : {δ : ℝ // 0 < δ}) (s : ℝ≥0) (ω : Ω) := roughVarianceDiffusionApprox ξ d.1 (X d s ω ())
  have hσsq (d : {δ : ℝ // 0 < δ}) {x : ℝ} (hx : 0 ≤ x) :
      |roughVarianceDiffusionApprox ξ d.1 x ^ 2 - ξ ^ 2 * x| ≤
        ξ ^ 2 * (Real.sqrt d.1 * (2 + x)) ∨ 1 < d.1 := by
    rcases le_or_gt d.1 1 with hd | hd
    swap
    · exact Or.inr hd
    refine Or.inl ?_
    have hd0 := d.2.le
    have hsd : d.1 ≤ Real.sqrt d.1 := by
      have h := Real.sq_sqrt hd0
      have h1 : Real.sqrt d.1 ≤ 1 := Real.sqrt_le_one.2 hd
      nlinarith only [h, h1, Real.sqrt_nonneg d.1]
    rw [roughVarianceDiffusionApprox, mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ξ)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ξ)
    rcases le_total x d.1 with h | h
    · rw [max_eq_left h, sub_self, zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg hx]
      refine h.trans (hsd.trans ?_)
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith only [hx])
    · rw [max_eq_right h]
      have h1 := Real.sq_sqrt hx
      have h2 := Real.sq_sqrt hd0
      have h3 : Real.sqrt x ≤ (1 + x) / 2 := by
        nlinarith only [h1, sq_nonneg (Real.sqrt x - 1)]
      have h4 : (Real.sqrt x - Real.sqrt d.1) ^ 2 - x
          = d.1 - 2 * (Real.sqrt d.1 * Real.sqrt x) := by
        rw [sub_sq, h1, h2]; ring
      have h5 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg d.1)
      have h6 := mul_nonneg (Real.sqrt_nonneg d.1) (Real.sqrt_nonneg x)
      have h7 := mul_nonneg (Real.sqrt_nonneg d.1) hx
      rw [h4, abs_le]
      constructor <;> nlinarith only [h5, h6, h7, hsd, hd0]
  have hσle (d : {δ : ℝ // 0 < δ}) (x : ℝ) :
      ‖roughVarianceDiffusionApprox ξ d.1 x‖ₑ ^ 2 ≤ ‖ξ‖ₑ ^ 2 * (1 + ‖x‖ₑ ^ (4 : ℝ)) := by
    have hr : |roughVarianceDiffusionApprox ξ d.1 x| ^ 2 ≤ |ξ| ^ 2 * (1 + |x| ^ 4) := by
      rw [roughVarianceDiffusionApprox, abs_mul, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hd0 := d.2.le
      have hm : d.1 ≤ max d.1 x := le_max_left _ _
      have h0 : 0 ≤ Real.sqrt (max d.1 x) - Real.sqrt d.1 :=
        sub_nonneg.2 (Real.sqrt_le_sqrt hm)
      rw [abs_of_nonneg h0]
      have h1 := Real.sq_sqrt (hd0.trans hm)
      have h2 := Real.sq_sqrt hd0
      have h3 : (Real.sqrt (max d.1 x) - Real.sqrt d.1) ^ 2 ≤ max d.1 x - d.1 := by
        have h4 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg d.1)
        nlinarith only [h1, h2, h4]
      have h5 : max d.1 x - d.1 ≤ |x| := by
        rcases le_total x d.1 with h | h
        · rw [max_eq_left h, sub_self]; exact abs_nonneg _
        · rw [max_eq_right h]; linarith only [le_abs_self x, hd0]
      refine h3.trans (h5.trans ?_)
      nlinarith only [sq_nonneg (|x| ^ 2 - 1), sq_nonneg (|x| - 1), abs_nonneg x]
    have h := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_one] at h
    simpa only [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast] using h
  let Mσ : ℝ≥0∞ := ‖ξ‖ₑ ^ 2 * (1 + M4)
  have hMσ : Mσ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩)
  have hσM (d) (s : ℝ≥0) (hs : s ≤ T) : ∫⁻ ω, ‖σ d s ω‖ₑ ^ 2 ∂Q ≤ Mσ := by
    refine (lintegral_mono fun ω ↦ hσle d (X d s ω ())).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
      lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (h4 d s hs))
  have hσp (d) : PathwiseSquareIntegrable (nullAugmentation 𝓕 Q) T (σ d) :=
    PathwiseSquareIntegrable.ofContinuous
      (fun s ↦ (lipschitzWith_roughVarianceDiffusionApprox ξ d.2).continuous.comp_stronglyMeasurable
        (hXadm d s).stronglyMeasurable)
      fun ω ↦ (lipschitzWith_roughVarianceDiffusionApprox ξ d.2).continuous.comp (hXc d ω)
  have hsq4 (a : ℝ≥0∞) : a ^ 2 ≤ 1 + a ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    rcases le_total a 1 with h | h
    · exact (pow_le_one' h 2).trans le_self_add
    · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
  have hadd4 (a b : ℝ≥0∞) : (a + b) ^ (4 : ℝ) ≤ 8 * (a ^ (4 : ℝ) + b ^ (4 : ℝ)) := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 4) (by norm_num)
    rwa [show (2 : ℝ≥0∞) ^ ((4 : ℝ) - 1) = 8 by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num] at h
  have hXsq (d) (s : ℝ≥0) (hs : s ≤ T) :
      ∫⁻ ω, ‖X d s ω ()‖ₑ ^ 2 ∂Q ≤ ((1 + M4).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩)]
    refine (lintegral_mono fun ω ↦ hsq4 _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact add_le_add le_rfl (h4 d s hs)
  have hdec (d : {δ : ℝ // 0 < δ}) :
      ∀ᵐ ω ∂Q, (∀ t ≤ T, ∫ u in Ioc 0 t, (X d (t - u) ω () - v₀) ∂L =
          (∫ s in Ioc 0 t, roughVarianceDriftApprox κ θ d.1 (X d s ω ()) ∂timeMeasure) +
            localItoMod (hB.filtered ()) (hσp d) t ω) ∧
        (∀ t ≤ T, 0 ≤ X d t ω ()) ∧ X d 0 ω () = v₀ := by
    filter_upwards [roughVarianceApprox_deconvolution hB hBc hH hH₂ d.2 (hX d T)
        (hXsq d) (hσp d),
      roughVarianceApprox_nonneg hB hBc hH hH₂ d.2 hv₀ hκθ (hX d T) (hXsq d) (hσp d),
      hX0 d] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- the Itô term in `L²`
  have hσm (d) : Measurable[(nullAugmentation 𝓕 Q).predictable] (Function.uncurry (σ d)) :=
    (hσp d).predictable.measurable
  have hσM' (d) : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖Function.uncurry (σ d) (s, ω)‖ₑ ^ 2 ∂Q ≤
      (Mσ.toNNReal : ℝ≥0∞) := fun s hs ↦ by
    rw [ENNReal.coe_toNNReal hMσ]
    exact hσM d s hs.2
  have hmem (d) := memLp_loading_of_lintegral_sq_le (hσm d) (hσM' d)
  let φσ (d : {δ : ℝ // 0 < δ}) : Lp ℝ 2 (trimMeasureT (μ := Q) T (nullAugmentation 𝓕 Q)) :=
    (hmem d).toLp _
  let I (d : {δ : ℝ // 0 < δ}) (t : ℝ≥0) (ω : Ω) : ℝ :=
    itoProcessCLM (hB.filtered ()) T t (φσ d) ω
  have hI (d) (t : ℝ≥0) (ht : t ≤ T) :
      localItoMod (hB.filtered ()) (hσp d) t =ᵐ[Q] I d t :=
    localItoMod_ae_eq_itoProcessCLM (hB.filtered ()) (hBc ()) (hσp d) (hmem d) ht
  have hI2 (d) (t : ℝ≥0) : MemLp (I d t) 2 Q := Lp.memLp _
  let br (d : {δ : ℝ // 0 < δ}) (t : ℝ≥0) (ω : Ω) : ℝ :=
    bracketProcess (μ := Q) T (φσ d) t ω
  have hφσ (d) : ∀ᵐ ω ∂Q, ∀ᵐ s ∂timeMeasureT T, (φσ d : ℝ≥0 × Ω → ℝ) (s, ω) = σ d s ω :=
    ae_ae_of_ae_trimMeasureT (hmem d).coeFn_toLp
  -- the errors against the limit drift and bracket
  let e (d : {δ : ℝ // 0 < δ}) (t : ℝ≥0) (ω : Ω) : ℝ :=
    ∫ s in Ioc 0 t, (roughVarianceDriftApprox κ θ d.1 (X d s ω ())
      - κ * (θ - X d s ω ())) ∂timeMeasure
  set c : ℝ := |κ| * T with hc
  have hc0 : 0 ≤ c := mul_nonneg (abs_nonneg _) T.coe_nonneg
  have hΦU (d : {δ : ℝ // 0 < δ}) (t : ℝ≥0) (ht : t ≤ T) :
      ∀ᵐ ω ∂Q, Φ t (U d ω) = I d t ω + e d t ω ∧ |e d t ω| ≤ c * d.1 := by
    filter_upwards [hdec d, hI d t ht] with ω ⟨h1, h2, h3⟩ h4'
    have := htfin t
    have hdi : IntegrableOn (fun s ↦ roughVarianceDriftApprox κ θ d.1 (X d s ω ()))
        (Ioc 0 t) timeMeasure :=
      (((lipschitzWith_roughVarianceDriftApprox κ θ d.1).continuous.comp
        (hXc d ω)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hli : IntegrableOn (fun s ↦ κ * (θ - X d s ω ())) (Ioc 0 t) timeMeasure :=
      ((continuous_const.mul (continuous_const.sub (hXc d ω))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    constructor
    · have hL1 : (∫ u in Ioc 0 t, (U d ω (clampT T (t - u)) - U d ω (clampT T 0)) ∂L) =
          ∫ u in Ioc 0 t, (X d (t - u) ω () - v₀) ∂L := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        simp only [hUe, min_eq_left (tsub_le_self.trans ht : t - u ≤ T), min_eq_left zero_le, h3]
      have hL2 : (∫ s in Ioc 0 t, κ * (θ - U d ω (clampT T s)) ∂timeMeasure) =
          ∫ s in Ioc 0 t, κ * (θ - X d s ω ()) ∂timeMeasure := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [hUe, min_eq_left (hs.2.trans ht)]
      have he : e d t ω = (∫ s in Ioc 0 t, roughVarianceDriftApprox κ θ d.1 (X d s ω ())
          ∂timeMeasure) - ∫ s in Ioc 0 t, κ * (θ - X d s ω ()) ∂timeMeasure :=
        integral_sub hdi hli
      simp only [Φ]
      rw [hL1, hL2, h1 t ht, he, h4']
      ring
    · have hb : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t),
          ‖roughVarianceDriftApprox κ θ d.1 (X d s ω ()) - κ * (θ - X d s ω ())‖ ≤
            |κ| * d.1 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hx := h2 s (hs.2.trans ht)
        have hm : |X d s ω () - max (X d s ω () - d.1) 0| ≤ d.1 := by
          rcases le_total (X d s ω () - d.1) 0 with h | h
          · rw [max_eq_right h, sub_zero, abs_of_nonneg hx]
            linarith only [h]
          · rw [max_eq_left h, sub_sub_cancel, abs_of_nonneg d.2.le]
        rw [Real.norm_eq_abs, roughVarianceDriftApprox, ← mul_sub, abs_mul,
          show θ - max (X d s ω () - d.1) 0 - (θ - X d s ω ())
            = X d s ω () - max (X d s ω () - d.1) 0 by ring]
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      have h := norm_integral_le_of_norm_le_const hb
      rw [Measure.real, Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal t.coe_nonneg] at h
      refine h.trans ?_
      rw [hc, mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (abs_nonneg _)) d.2.le
  -- uniform fourth moments
  have hUX (d) (s : ℝ≥0) : ∫⁻ ω, ‖U d ω (clampT T s)‖ₑ ^ (4 : ℝ) ∂Q ≤ M4 := by
    simp only [hUe]
    exact h4 d _ (min_le_right _ _)
  have hUj (d) : Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ ‖U d ω (clampT T s)‖ₑ) :=
    (continuous_ext.measurable.comp
      (((hUm d).comp measurable_snd).prodMk measurable_fst)).eNorm
  set mL : ℝ≥0∞ := L (Ioc 0 T) with hmL
  have hmLtop : mL ≠ ∞ := by
    have := hLfin T
    rw [hmL, ← Measure.restrict_apply_univ]
    exact measure_ne_top _ _
  set CF : ℝ≥0∞ := 8 * (M4 + M4) with hCF
  set CG : ℝ≥0∞ := ‖κ‖ₑ ^ (4 : ℝ) * (8 * (‖θ‖ₑ ^ (4 : ℝ) + M4)) with hCG
  set CΦ : ℝ≥0∞ := 8 * (mL ^ (4 : ℝ) * CF + (T : ℝ≥0∞) ^ (4 : ℝ) * CG) with hCΦ
  have h8 : (8 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hr4 {a : ℝ≥0∞} (ha : a ≠ ∞) : a ^ (4 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ha
  have hCFtop : CF ≠ ∞ := ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hM4, hM4⟩)
  have hCGtop : CG ≠ ∞ := ENNReal.mul_ne_top (hr4 eNorm_ne_top)
    (ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hr4 eNorm_ne_top, hM4⟩))
  have hCΦtop : CΦ ≠ ∞ := ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (hr4 hmLtop) hCFtop,
      ENNReal.mul_ne_top (hr4 ENNReal.coe_ne_top) hCGtop⟩)
  have htime (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ _ in Ioc 0 t, (1 : ℝ≥0∞) ∂timeMeasure ≤ T := by
    rw [setLIntegral_one, timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal]
    exact ENNReal.coe_le_coe.2 ht
  have hΦ4 (d : {δ : ℝ // 0 < δ}) (t : ℝ≥0) (ht : t ≤ T) :
      ∫⁻ ω, ‖Φ t (U d ω)‖ₑ ^ (4 : ℝ) ∂Q ≤ CΦ := by
    let F (u : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
      ‖U d ω (clampT T (t - u))‖ₑ + ‖U d ω (clampT T 0)‖ₑ
    let G (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ‖κ‖ₑ * (‖θ‖ₑ + ‖U d ω (clampT T s)‖ₑ)
    have hFm : Measurable (Function.uncurry F) :=
      ((hUj d).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).add
        ((hUj d).comp (measurable_const.prodMk measurable_snd))
    have hGm : Measurable (Function.uncurry G) :=
      (measurable_const.add (hUj d)).const_mul _
    have hF4 (u : ℝ≥0) : ∫⁻ ω, F u ω ^ (4 : ℝ) ∂Q ≤ CF := by
      refine (lintegral_mono fun ω ↦ hadd4 _ _).trans ?_
      have hm : Measurable fun ω ↦ ‖U d ω (clampT T (t - u))‖ₑ ^ (4 : ℝ) :=
        ((hUj d).comp (measurable_prodMk_left (x := t - u))).pow_const _
      rw [lintegral_const_mul' _ _ h8, lintegral_add_left hm]
      exact mul_le_mul' le_rfl (add_le_add (hUX d _) (hUX d _))
    have hG4 (s : ℝ≥0) : ∫⁻ ω, G s ω ^ (4 : ℝ) ∂Q ≤ CG := by
      simp only [G, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
      rw [lintegral_const_mul' _ _ (hr4 eNorm_ne_top)]
      refine mul_le_mul' le_rfl ((lintegral_mono fun ω ↦ hadd4 _ _).trans ?_)
      rw [lintegral_const_mul' _ _ h8, lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one]
      exact mul_le_mul' le_rfl (add_le_add le_rfl (hUX d s))
    have := hLfin t
    have := htfin t
    have hpt (ω : Ω) : ‖Φ t (U d ω)‖ₑ ≤
        (∫⁻ u in Ioc 0 t, 1 * F u ω ∂L) + ∫⁻ s in Ioc 0 t, 1 * G s ω ∂timeMeasure := by
      simp only [one_mul]
      refine eNorm_sub_le.trans (add_le_add ?_ ?_)
      · exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun u ↦ eNorm_sub_le)
      · refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s ↦ ?_)
        simp only [G, enorm_mul]
        exact mul_le_mul' le_rfl eNorm_sub_le
    refine (lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow (hpt ω) (by norm_num)).trans
      (hadd4 _ _)).trans ?_
    have hm1 : Measurable fun ω ↦ (∫⁻ u in Ioc 0 t, 1 * F u ω ∂L) ^ (4 : ℝ) := by
      simp only [one_mul]
      exact (hFm.comp measurable_swap).lintegral_prod_right'.pow_const _
    rw [lintegral_const_mul' _ _ h8, lintegral_add_left hm1]
    refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
    · refine (lintegral_rpow_four_weighted_le measurable_const hFm (ae_of_all _ hF4)).trans ?_
      refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl
      rw [setLIntegral_one]
      exact measure_mono (Ioc_subset_Ioc_right ht)
    · refine (lintegral_rpow_four_weighted_le measurable_const hGm (ae_of_all _ hG4)).trans ?_
      exact mul_le_mul' (ENNReal.rpow_le_rpow (htime t ht) (by norm_num)) le_rfl
  set CA : ℝ≥0∞ := (T : ℝ≥0∞) ^ (4 : ℝ) * (‖ξ ^ 2‖ₑ ^ (4 : ℝ) * M4) with hCA
  have hCAtop : CA ≠ ∞ := ENNReal.mul_ne_top (hr4 ENNReal.coe_ne_top)
    (ENNReal.mul_ne_top (hr4 eNorm_ne_top) hM4)
  have hA4 (d : {δ : ℝ // 0 < δ}) (t : ℝ≥0) (ht : t ≤ T) :
      ∫⁻ ω, ‖A t (U d ω)‖ₑ ^ (4 : ℝ) ∂Q ≤ CA := by
    let G (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ‖ξ ^ 2‖ₑ * ‖U d ω (clampT T s)‖ₑ
    have hGm : Measurable (Function.uncurry G) := (hUj d).const_mul _
    have hG4 (s : ℝ≥0) : ∫⁻ ω, G s ω ^ (4 : ℝ) ∂Q ≤ ‖ξ ^ 2‖ₑ ^ (4 : ℝ) * M4 := by
      simp only [G, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
      rw [lintegral_const_mul' _ _ (hr4 eNorm_ne_top)]
      exact mul_le_mul' le_rfl (hUX d s)
    have hpt (ω : Ω) : ‖A t (U d ω)‖ₑ ≤ ∫⁻ s in Ioc 0 t, 1 * G s ω ∂timeMeasure := by
      simp only [one_mul]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s ↦ ?_)
      simp only [G, enorm_mul]
      refine mul_le_mul' le_rfl (enorm_le_iff_norm_le.2 ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have := htfin t
    refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hpt ω) (by norm_num)).trans ?_
    refine (lintegral_rpow_four_weighted_le measurable_const hGm (ae_of_all _ hG4)).trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow (htime t ht) (by norm_num)) le_rfl
  have hsqsq (x : ℝ) : ‖x ^ 2‖ₑ ^ 2 = ‖x‖ₑ ^ (4 : ℝ) := by
    rw [enorm_pow, ← pow_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  -- passing an identity to the limit
  have hlaw (n : ℕ) (f : C(Icc (0 : ℝ≥0) T, ℝ) → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ w, f w ∂(ν n : Measure _) = ∫⁻ ω, f (U (δ n) ω) ∂Q := lintegral_map hf (hUm _)
  have hlimit (F : C(Icc (0 : ℝ≥0) T, ℝ) → ℝ) (hF : Continuous F) (C2 : ℝ≥0∞) (hC2 : C2 ≠ ∞)
      (h2 : ∀ d, ∫⁻ ω, ‖F (U d ω)‖ₑ ^ 2 ∂Q ≤ C2) (K : ℝ)
      (hK : ∀ n, |∫ ω, F (U (δ n) ω) ∂Q| ≤ K * Real.sqrt (δ n).1) : ∫ w, F w ∂P = 0 := by
    have ht := tendsto_integral_of_tendsto_of_lintegral_sq_le hlim hF hC2 fun n ↦ by
      rw [Function.comp_apply, hlaw _ _ (hF.measurable.eNorm.pow_const _)]
      exact h2 _
    have h0 : Tendsto (fun n ↦ ∫ w, F w ∂(ν (φ n) : Measure _)) atTop (𝓝 0) := by
      have hs : Tendsto (fun n ↦ K * Real.sqrt (δ (φ n)).1) atTop (𝓝 0) := by
        have h := ((Real.continuous_sqrt.tendsto 0).comp
          (hδ0.comp hφ.tendsto_atTop)).const_mul K
        rwa [Real.sqrt_zero, mul_zero] at h
      refine squeeze_zero_norm (fun n ↦ ?_) hs
      change ‖∫ w, F w ∂Q.map (U (δ (φ n)))‖ ≤ _
      rw [integral_map (hUm _).aemeasurable hF.aestronglyMeasurable]
      exact hK (φ n)
    exact tendsto_nhds_unique ht h0
  have hsecond (F : C(Icc (0 : ℝ≥0) T, ℝ) → ℝ) (hF : Continuous F) (C2 : ℝ≥0∞) (hC2 : C2 ≠ ∞)
      (h2 : ∀ d, ∫⁻ ω, ‖F (U d ω)‖ₑ ^ 2 ∂Q ≤ C2) : MemLp F 2 P := by
    have h := lintegral_enorm_sq_le_of_tendsto hlim hF (C := C2) fun n ↦ by
      rw [Function.comp_apply, hlaw _ _ (hF.measurable.eNorm.pow_const _)]
      exact h2 _
    refine (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
      ⟨(hF.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg (F x))]
    have he (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp only [he]
    exact h.trans_lt hC2.lt_top
  have hΦ2 (d : {δ : ℝ // 0 < δ}) (t : ℝ≥0) (ht : t ≤ T) :
      ∫⁻ ω, ‖Φ t (U d ω)‖ₑ ^ 2 ∂Q ≤ 1 + CΦ := by
    refine (lintegral_mono fun ω ↦ hsq4 _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact add_le_add le_rfl (hΦ4 d t ht)
  have h1CΦ : 1 + CΦ ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCΦtop⟩
  have hΦL2 (t : ℝ≥0) (ht : t ≤ T) : MemLp (Φ t) 2 P :=
    hsecond _ (hΦc t) _ h1CΦ fun d ↦ hΦ2 d t ht
  -- the second moment of `Φ² - A`
  let N (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ := Φ t w ^ 2 - A t w
  set CN : ℝ≥0∞ := 2 * (CΦ + (1 + CA)) with hCN
  have hCNtop : CN ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.add_ne_top.2 ⟨hCΦtop, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCAtop⟩⟩)
  have hNc (t : ℝ≥0) : Continuous (N t) := ((hΦc t).pow 2).sub (hAc t)
  have hadd2 (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
    simpa only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] using h
  have hN2 (d : {δ : ℝ // 0 < δ}) (t : ℝ≥0) (ht : t ≤ T) :
      ∫⁻ ω, ‖N t (U d ω)‖ₑ ^ 2 ∂Q ≤ CN := by
    have hpt (ω : Ω) : ‖N t (U d ω)‖ₑ ^ 2 ≤
        2 * (‖Φ t (U d ω)‖ₑ ^ (4 : ℝ) + (1 + ‖A t (U d ω)‖ₑ ^ (4 : ℝ))) := by
      refine (pow_le_pow_left' eNorm_sub_le 2).trans ((hadd2 _ _).trans ?_)
      rw [hsqsq]
      exact mul_le_mul' le_rfl (add_le_add le_rfl (hsq4 _))
    have hm : Measurable fun ω ↦ ‖Φ t (U d ω)‖ₑ ^ (4 : ℝ) :=
      (((hΦc t).measurable.comp (hUm d)).eNorm).pow_const _
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hm,
      lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact mul_le_mul' le_rfl (add_le_add (hΦ4 d t ht) (add_le_add le_rfl (hA4 d t ht)))
  have hNL2 (t : ℝ≥0) (ht : t ≤ T) : MemLp (N t) 2 P :=
    hsecond _ (hNc t) _ hCNtop fun d ↦ hN2 d t ht
  -- second moments of the tested increments
  have htest (g : C(Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ) (s : ℝ≥0) (d : {δ : ℝ // 0 < δ})
      (Y Y' : C(Icc (0 : ℝ≥0) T, ℝ) → ℝ) (hY : Measurable Y) {CY CY' : ℝ≥0∞}
      (h : ∫⁻ ω, ‖Y (U d ω)‖ₑ ^ 2 ∂Q ≤ CY) (h' : ∫⁻ ω, ‖Y' (U d ω)‖ₑ ^ 2 ∂Q ≤ CY') :
      ∫⁻ ω, ‖g (stopPath s (U d ω)) * (Y (U d ω) - Y' (U d ω))‖ₑ ^ 2 ∂Q ≤
        ‖‖g‖‖ₑ ^ 2 * (2 * (CY + CY')) := by
    have hg (x) : ‖g x‖ₑ ≤ ‖‖g‖‖ₑ := enorm_le_iff_norm_le.2
      ((g.norm_coe_le_norm x).trans_eq (Real.norm_of_nonneg (norm_nonneg g)).symm)
    have hpt (ω : Ω) : ‖g (stopPath s (U d ω)) * (Y (U d ω) - Y' (U d ω))‖ₑ ^ 2 ≤
        ‖‖g‖‖ₑ ^ 2 * (2 * (‖Y (U d ω)‖ₑ ^ 2 + ‖Y' (U d ω)‖ₑ ^ 2)) := by
      rw [enorm_mul, mul_pow]
      exact mul_le_mul' (pow_le_pow_left' (hg _) 2)
        ((pow_le_pow_left' eNorm_sub_le 2).trans (hadd2 _ _))
    have hm : Measurable fun ω ↦ ‖Y (U d ω)‖ₑ ^ 2 := ((hY.comp (hUm d)).eNorm).pow_const _
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hm]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add h h'))
  have hZ (g : C(Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ) (s : ℝ≥0) (d : {δ : ℝ // 0 < δ}) :
      StronglyMeasurable[(nullAugmentation 𝓕 Q) s] fun ω ↦ g (stopPath s (U d ω)) := by
    have h : Measurable[(nullAugmentation 𝓕 Q) s] fun ω ↦ stopPath s (U d ω) := by
      let : MeasurableSpace Ω := (nullAugmentation 𝓕 Q) s
      refine ContinuousMap.measurable_iff_eval.2 fun r ↦ ?_
      have he : (fun ω ↦ stopPath s (U d ω) r) = fun ω ↦ X d (min r.1 s) ω () :=
        funext fun ω ↦ hU _ _ _
      rw [he]
      exact (hXadm d _).mono ((nullAugmentation 𝓕 Q).mono (min_le_right _ _)) le_rfl
    exact (g.continuous.measurable.comp h).stronglyMeasurable
  have hZb (g : C(Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ) (s : ℝ≥0) (d : {δ : ℝ // 0 < δ}) :
      AEStronglyMeasurable (fun ω ↦ g (stopPath s (U d ω))) Q :=
    ((hZ g s d).mono ((nullAugmentation 𝓕 Q).le s)).aestronglyMeasurable
  have hZi (g : C(Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ) (s : ℝ≥0) (d : {δ : ℝ // 0 < δ}) {Y : Ω → ℝ}
      (hY : Integrable Y Q) : Integrable (fun ω ↦ g (stopPath s (U d ω)) * Y ω) Q :=
    hY.bdd_mul (hZb g s d) (ae_of_all _ fun ω ↦ g.norm_coe_le_norm _)
  have hZle (g : C(Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ) (s : ℝ≥0) (d : {δ : ℝ // 0 < δ}) {Y W : Ω → ℝ}
      (hW : Integrable W Q) (h : ∀ᵐ ω ∂Q, |Y ω| ≤ W ω) :
      |∫ ω, g (stopPath s (U d ω)) * Y ω ∂Q| ≤ ‖g‖ * ∫ ω, W ω ∂Q := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hW.const_mul _) (h.mono fun ω hω ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (Y ω)]
    exact mul_le_mul (g.norm_coe_le_norm _) hω (abs_nonneg _) (norm_nonneg _)
  have hδc (n : ℕ) : c * (δ n).1 ≤ c * Real.sqrt (δ n).1 ∧ Real.sqrt (δ n).1 ≤ 1 ∧
      (δ n).1 ≤ Real.sqrt (δ n).1 := by
    have h0 := (δ n).2.le
    have h1 : Real.sqrt (δ n).1 ≤ 1 := Real.sqrt_le_one.2 (hδ1 n)
    have h2 : (δ n).1 ≤ Real.sqrt (δ n).1 := by
      have h := Real.sq_sqrt h0
      nlinarith only [h, h1, Real.sqrt_nonneg (δ n).1]
    exact ⟨mul_le_mul_of_nonneg_left h2 hc0, h1, h2⟩
  have hIs (d) (g : C(Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
      ∫ ω, g (stopPath s (U d ω)) * I d t ω ∂Q = ∫ ω, g (stopPath s (U d ω)) * I d s ω ∂Q :=
    integral_mul_eq_of_condExp ((nullAugmentation 𝓕 Q).le s) (hZ g s d)
      (fun ω ↦ g.norm_coe_le_norm _) ((hI2 d t).integrable one_le_two)
      (itoIntegralProcessGen_isMartingale (hB.filtered ()) T (φσ d) hst)
  -- the resolved process is a martingale under the limit law
  have hΦ0 (g : C(Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ) (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) :
      ∫ w, g (stopPath s w) * (Φ t w - Φ s w) ∂P = 0 := by
    have hs := hst.trans ht
    refine hlimit (fun w ↦ g (stopPath s w) * (Φ t w - Φ s w))
      ((g.continuous.comp (continuous_stopPath s)).mul ((hΦc t).sub (hΦc s)))
      (‖‖g‖‖ₑ ^ 2 * (2 * ((1 + CΦ) + (1 + CΦ))))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.mul_ne_top
        ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨h1CΦ, h1CΦ⟩)))
      (fun d ↦ htest g s d (Φ t) (Φ s) (hΦc t).measurable (hΦ2 d t ht) (hΦ2 d s hs))
      (‖g‖ * (2 * c)) fun n ↦ ?_
    set d := δ n with hd
    have heI (r : ℝ≥0) : Integrable (fun ω ↦ Φ r (U d ω) - I d r ω) Q → True := fun _ ↦ trivial
    have hΦi (r : ℝ≥0) (hr : r ≤ T) : Integrable (fun ω ↦ Φ r (U d ω)) Q := by
      refine MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq
        ((hΦc r).comp_aestronglyMeasurable (hUm d).aestronglyMeasurable)).2
        ⟨(((hΦc r).pow 2).comp_aestronglyMeasurable (hUm d).aestronglyMeasurable), ?_⟩)
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg (Φ r (U d x)))]
      have he (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp only [he]
      exact (hΦ2 d r hr).trans_lt h1CΦ.lt_top
    have hIi (r : ℝ≥0) : Integrable (I d r) Q := (hI2 d r).integrable one_le_two
    have hei (r : ℝ≥0) (hr : r ≤ T) : Integrable (fun ω ↦ Φ r (U d ω) - I d r ω) Q :=
      (hΦi r hr).sub (hIi r)
    have hsplit : (∫ ω, g (stopPath s (U d ω)) * (Φ t (U d ω) - Φ s (U d ω)) ∂Q) =
        ∫ ω, g (stopPath s (U d ω)) * ((Φ t (U d ω) - I d t ω) - (Φ s (U d ω) - I d s ω))
          ∂Q := by
      have h1 := hZi g s d (hIi t)
      have h2 := hZi g s d (hIi s)
      have h3 := hZi g s d ((hei t ht).sub (hei s hs))
      have he : (fun ω ↦ g (stopPath s (U d ω)) * (Φ t (U d ω) - Φ s (U d ω))) =
          fun ω ↦ g (stopPath s (U d ω)) * ((Φ t (U d ω) - I d t ω) - (Φ s (U d ω) - I d s ω))
            + (g (stopPath s (U d ω)) * I d t ω - g (stopPath s (U d ω)) * I d s ω) := by
        funext ω
        ring
      rw [he, integral_add (by exact h3) (by exact h1.sub h2), integral_sub h1 h2,
        hIs d g hst, sub_self, add_zero]
    rw [hsplit]
    refine (hZle g s d (W := fun _ ↦ 2 * c * Real.sqrt d.1) (integrable_const _) ?_).trans_eq ?_
    · filter_upwards [hΦU d t ht, hΦU d s hs] with ω h1 h2
      have e1 : Φ t (U d ω) - I d t ω = e d t ω := by rw [h1.1]; ring
      have e2 : Φ s (U d ω) - I d s ω = e d s ω := by rw [h2.1]; ring
      rw [e1, e2]
      refine (abs_sub _ _).trans ?_
      linarith only [h1.2, h2.2, (hδc n).1]
    · rw [integral_const, probReal_univ, one_smul, ← mul_assoc]
  -- and so is its square minus the bracket
  have hW (d : {δ : ℝ // 0 < δ}) :
      ∃ W : Ω → ℝ, Integrable W Q ∧ ∫ ω, W ω ∂Q ≤ ξ ^ 2 * (T * (3 + M4.toReal)) ∧
        (∀ ω, 0 ≤ W ω) ∧ ∀ᵐ ω ∂Q, ∀ t ≤ T, d.1 ≤ 1 →
          |br d t ω - A t (U d ω)| ≤ Real.sqrt d.1 * W ω := by
    let μT := timeMeasure.restrict (Ioc 0 T)
    have := htfin T
    have hμT : μT.real univ = (T : ℝ) := by
      rw [Measure.real, Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal T.coe_nonneg]
    let W (ω : Ω) : ℝ := ∫ s, ξ ^ 2 * (2 + |X d s ω ()|) ∂μT
    have hXi : Integrable (fun p : ℝ≥0 × Ω ↦ |X d p.1 p.2 ()|) (μT.prod Q) := by
      refine ⟨(hXj d).abs.aestronglyMeasurable, ?_⟩
      change ∫⁻ p, ‖|X d p.1 p.2 ()|‖ₑ ∂(μT.prod Q) < ∞
      have hm : Measurable fun p : ℝ≥0 × Ω ↦ ‖|X d p.1 p.2 ()|‖ₑ := (hXj d).abs.eNorm
      rw [lintegral_prod _ hm.aemeasurable]
      have hb : ∫⁻ s, ∫⁻ ω, ‖|X d s ω ()|‖ₑ ∂Q ∂μT ≤ ∫⁻ _, (1 + M4) ∂μT := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have h1 (ω : Ω) : ‖|X d s ω ()|‖ₑ ≤ 1 + ‖X d s ω ()‖ₑ ^ (4 : ℝ) := by
          rw [Real.enorm_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
          rcases le_total (‖X d s ω ()‖ₑ) 1 with h | h
          · exact h.trans le_self_add
          · exact (le_self_pow₀ h (by norm_num)).trans le_add_self
        refine (lintegral_mono h1).trans ?_
        rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
        exact add_le_add le_rfl (h4 d s hs.2)
      refine hb.trans_lt ?_
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hM4.lt_top⟩)
        (measure_lt_top _ _)
    have hfi : Integrable (fun p : ℝ≥0 × Ω ↦ ξ ^ 2 * (2 + |X d p.1 p.2 ()|)) (μT.prod Q) :=
      ((integrable_const 2).add hXi).const_mul _
    have hWi : Integrable W Q := hfi.integral_prod_right
    have hXs (s : ℝ≥0) (hs : s ≤ T) : Integrable (fun ω ↦ |X d s ω ()|) Q ∧
        ∫ ω, |X d s ω ()| ∂Q ≤ 1 + M4.toReal := by
      have h1 (ω : Ω) : ‖|X d s ω ()|‖ₑ ≤ 1 + ‖X d s ω ()‖ₑ ^ (4 : ℝ) := by
        rw [Real.enorm_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        rcases le_total (‖X d s ω ()‖ₑ) 1 with h | h
        · exact h.trans le_self_add
        · exact (le_self_pow₀ h (by norm_num)).trans le_add_self
      have hb : ∫⁻ ω, ‖|X d s ω ()|‖ₑ ∂Q ≤ 1 + M4 := by
        refine (lintegral_mono h1).trans ?_
        rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
        exact add_le_add le_rfl (h4 d s hs)
      have hfin : 1 + M4 ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩
      refine ⟨⟨(hXmeas d s).abs.aestronglyMeasurable, hb.trans_lt hfin.lt_top⟩, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hXmeas d s).abs.aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hM4]
      refine (lintegral_mono fun ω ↦ ?_).trans hb
      rw [Real.enorm_eq_ofReal (abs_nonneg _)]
    refine ⟨W, hWi, ?_, fun ω ↦ integral_nonneg fun s ↦ by positivity, ?_⟩
    · have hsw : ∫ ω, W ω ∂Q = ∫ s, ∫ ω, ξ ^ 2 * (2 + |X d s ω ()|) ∂Q ∂μT :=
        (integral_integral_swap hfi).symm
      rw [hsw]
      have hb : ∀ᵐ s ∂μT, (∫ ω, ξ ^ 2 * (2 + |X d s ω ()|) ∂Q) ≤ ξ ^ 2 * (3 + M4.toReal) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        obtain ⟨hi, hle⟩ := hXs s hs.2
        rw [integral_const_mul, integral_add (integrable_const 2) hi, integral_const,
          probReal_univ, one_smul]
        exact mul_le_mul_of_nonneg_left (by linarith only [hle]) (sq_nonneg _)
      refine (integral_mono_ae hfi.integral_prod_left (integrable_const _) hb).trans_eq ?_
      rw [integral_const, hμT, smul_eq_mul]
      ring
    · filter_upwards [hdec d, hφσ d] with ω ⟨h1', h2, h3'⟩ h3 t ht hd
      have hμle : timeMeasure.restrict (Ioc 0 t) ≤ μT :=
        Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)
      have hσc : Continuous fun s ↦ σ d s ω :=
        (lipschitzWith_roughVarianceDiffusionApprox ξ d.2).continuous.comp (hXc d ω)
      have hbr : br d t ω = ∫ s in Ioc 0 t, σ d s ω ^ 2 ∂timeMeasure := by
        simp only [br]
        rw [bracketProcess_eq (μ := Q) T (φσ d) ht, bracketRep]
        refine integral_congr_ae ?_
        filter_upwards [ae_mono hμle h3] with s hs
        rw [hs]
      have hAe : A t (U d ω) = ∫ s in Ioc 0 t, ξ ^ 2 * X d s ω () ∂timeMeasure := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [hUe, min_eq_left (hs.2.trans ht)]
        rw [max_eq_left (h2 s (hs.2.trans ht))]
      have hci {f : ℝ≥0 → ℝ} (hf : Continuous f) : Integrable f μT :=
        (hf.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := T))).mono_set
          Ioc_subset_Icc_self
      have h1 : Integrable (fun s ↦ σ d s ω ^ 2) (timeMeasure.restrict (Ioc 0 t)) :=
        (hci (hσc.pow 2)).mono_measure hμle
      have h1' : Integrable (fun s ↦ ξ ^ 2 * X d s ω ()) (timeMeasure.restrict (Ioc 0 t)) :=
        (hci (continuous_const.mul (hXc d ω))).mono_measure hμle
      have hg : Integrable (fun s ↦ Real.sqrt d.1 * (ξ ^ 2 * (2 + |X d s ω ()|))) μT :=
        hci (continuous_const.mul (continuous_const.mul (continuous_const.add (hXc d ω).abs)))
      have hb : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t), ‖σ d s ω ^ 2 - ξ ^ 2 * X d s ω ()‖ ≤
          Real.sqrt d.1 * (ξ ^ 2 * (2 + |X d s ω ()|)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hx := h2 s (hs.2.trans ht)
        rcases hσsq d hx with h | h
        · rw [Real.norm_eq_abs, abs_of_nonneg hx]
          exact h.trans_eq (by ring)
        · exact absurd hd (not_le.2 h)
      rw [hbr, hAe, ← integral_sub h1 h1', ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hg.mono_measure hμle) hb).trans ?_
      rw [← integral_const_mul]
      exact integral_mono_measure hμle (ae_of_all _ fun s ↦ by positivity) hg
  have hN0 (g : C(Icc (0 : ℝ≥0) T, ℝ) →ᵇ ℝ) (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) :
      ∫ w, g (stopPath s w) * (N t w - N s w) ∂P = 0 := by
    have hs := hst.trans ht
    set KW : ℝ := ξ ^ 2 * (T * (3 + M4.toReal)) with hKW
    set KΦ : ℝ := (1 + CΦ).toReal with hKΦ
    refine hlimit (fun w ↦ g (stopPath s w) * (N t w - N s w))
      ((g.continuous.comp (continuous_stopPath s)).mul ((hNc t).sub (hNc s)))
      (‖‖g‖‖ₑ ^ 2 * (2 * (CN + CN)))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.mul_ne_top
        ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hCNtop, hCNtop⟩)))
      (fun d ↦ htest g s d (N t) (N s) (hNc t).measurable (hN2 d t ht) (hN2 d s hs))
      (‖g‖ * (4 * c * KΦ + 6 * c ^ 2 + 2 * KW)) fun n ↦ ?_
    set d := δ n with hd
    obtain ⟨W, hWi, hWle, hW0, hWb⟩ := hW d
    have hint {Y : C(Icc (0 : ℝ≥0) T, ℝ) → ℝ} (hY : Continuous Y) {C2 : ℝ≥0∞} (hC2 : C2 ≠ ∞)
        (h : ∫⁻ ω, ‖Y (U d ω)‖ₑ ^ 2 ∂Q ≤ C2) : MemLp (fun ω ↦ Y (U d ω)) 2 Q := by
      refine (memLp_two_iff_integrable_sq
        (hY.comp_aestronglyMeasurable (hUm d).aestronglyMeasurable)).2
        ⟨((hY.pow 2).comp_aestronglyMeasurable (hUm d).aestronglyMeasurable), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg (Y (U d x)))]
      have he (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp only [he]
      exact h.trans_lt hC2.lt_top
    have hΦi (r : ℝ≥0) (hr : r ≤ T) : Integrable (fun ω ↦ |Φ r (U d ω)|) Q :=
      ((hint (hΦc r) h1CΦ (hΦ2 d r hr)).integrable one_le_two).abs
    have hΦ1 (r : ℝ≥0) (hr : r ≤ T) : ∫ ω, |Φ r (U d ω)| ∂Q ≤ KΦ := by
      have hm : AEStronglyMeasurable (fun ω ↦ |Φ r (U d ω)|) Q := (hΦi r hr).1
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) hm, hKΦ]
      refine ENNReal.toReal_mono h1CΦ ?_
      have h1 (ω : Ω) : ENNReal.ofReal |Φ r (U d ω)| ≤ 1 + ‖Φ r (U d ω)‖ₑ ^ (4 : ℝ) := by
        rw [← Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast]
        rcases le_total (‖Φ r (U d ω)‖ₑ) 1 with h | h
        · exact h.trans le_self_add
        · exact (le_self_pow₀ h (by norm_num)).trans le_add_self
      refine (lintegral_mono h1).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
      exact add_le_add le_rfl (hΦ4 d r hr)
    let Mq (r : ℝ≥0) (ω : Ω) : ℝ := I d r ω ^ 2 - br d r ω
    have hMqc (r : ℝ≥0) (hr : r ≤ T) : Q[Mq r | (nullAugmentation 𝓕 Q) s] =ᵐ[Q] Mq s →
        True := fun _ ↦ trivial
    have hbri (r : ℝ≥0) (hr : r ≤ T) : Integrable (br d r) Q := by
      have hA2 : Integrable (fun ω ↦ A r (U d ω)) Q := by
        refine (hint (hAc r) (C2 := 1 + CA) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCAtop⟩)
          ?_).integrable one_le_two
        refine (lintegral_mono fun ω ↦ hsq4 _).trans ?_
        rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
        exact add_le_add le_rfl (hA4 d r hr)
      have hdiff : Integrable (fun ω ↦ br d r ω - A r (U d ω)) Q := by
        refine (hWi.const_mul (Real.sqrt d.1)).mono' ?_ ?_
        · have hbm : AEStronglyMeasurable (br d r) Q :=
            ((bracketProcess_adapted (μ := Q) T (φσ d) r).mono
              ((nullAugmentation 𝓕 Q).le r) le_rfl).aestronglyMeasurable
          exact hbm.sub hA2.1
        · filter_upwards [hWb] with ω h
          rw [Real.norm_eq_abs]
          exact h r hr (hδ1 n)
      have he : br d r = fun ω ↦ (br d r ω - A r (U d ω)) + A r (U d ω) :=
        funext fun ω ↦ (sub_add_cancel _ _).symm
      rw [he]
      exact hdiff.add hA2
    have hMqi (r : ℝ≥0) (hr : r ≤ T) : Integrable (Mq r) Q :=
      (hI2 d r).integrable_sq.sub (hbri r hr)
    have hMqs : ∫ ω, g (stopPath s (U d ω)) * Mq t ω ∂Q =
        ∫ ω, g (stopPath s (U d ω)) * Mq s ω ∂Q :=
      integral_mul_eq_of_condExp ((nullAugmentation 𝓕 Q).le s) (hZ g s d)
        (fun ω ↦ g.norm_coe_le_norm _) (hMqi t ht)
        (condExp_sq_sub_bracket (hB.filtered ()) T (φσ d) hst ht)
    have hNi (r : ℝ≥0) (hr : r ≤ T) : Integrable (fun ω ↦ N r (U d ω)) Q :=
      (hint (hNc r) hCNtop (hN2 d r hr)).integrable one_le_two
    have hDi (r : ℝ≥0) (hr : r ≤ T) : Integrable (fun ω ↦ N r (U d ω) - Mq r ω) Q :=
      (hNi r hr).sub (hMqi r hr)
    have hDb (r : ℝ≥0) (hr : r ≤ T) : ∀ᵐ ω ∂Q, |N r (U d ω) - Mq r ω| ≤
        Real.sqrt d.1 * (2 * c * |Φ r (U d ω)| + 3 * c ^ 2 + W ω) := by
      filter_upwards [hΦU d r hr, hWb] with ω h1 h2
      have hb := h2 r hr (hδ1 n)
      obtain ⟨hcd, hs1, hds⟩ := hδc n
      rw [← hd] at hcd hs1 hds
      set x := Φ r (U d ω)
      set y := e d r ω
      have hIe : I d r ω = x - y := by rw [h1.1]; ring
      have hy : |y| ≤ c * d.1 := h1.2
      have hD : N r (U d ω) - Mq r ω = 2 * x * y - y ^ 2 + (br d r ω - A r (U d ω)) := by
        simp only [N, Mq, x, hIe]
        ring
      have hd0 := d.2.le
      have hd1 : d.1 ≤ 1 := hδ1 n
      have h2xy : |2 * x * y| ≤ 2 * c * |x| * Real.sqrt d.1 := by
        rw [abs_mul, abs_mul, abs_two]
        have h := mul_le_mul_of_nonneg_left (hy.trans hcd) (by positivity : (0 : ℝ) ≤ 2 * |x|)
        linarith only [h]
      have hy2 : |y ^ 2| ≤ 3 * c ^ 2 * Real.sqrt d.1 := by
        rw [abs_pow]
        have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
        have hdd : d.1 ^ 2 ≤ Real.sqrt d.1 := by
          refine le_trans ?_ hds
          nlinarith only [hd0, hd1]
        have h' := mul_le_mul_of_nonneg_left hdd (sq_nonneg c)
        have h'' := mul_nonneg (sq_nonneg c) (Real.sqrt_nonneg d.1)
        rw [mul_pow] at h
        linarith only [h, h', h'']
      rw [hD]
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) hb).trans ?_)
      linarith only [h2xy, hy2]
    have hsplit : (∫ ω, g (stopPath s (U d ω)) * (N t (U d ω) - N s (U d ω)) ∂Q) =
        (∫ ω, g (stopPath s (U d ω)) * (N t (U d ω) - Mq t ω) ∂Q)
          - ∫ ω, g (stopPath s (U d ω)) * (N s (U d ω) - Mq s ω) ∂Q := by
      have h1 := hZi g s d (hMqi t ht)
      have h2 := hZi g s d (hMqi s hs)
      have h3 := hZi g s d (hDi t ht)
      have h4' := hZi g s d (hDi s hs)
      have he : (fun ω ↦ g (stopPath s (U d ω)) * (N t (U d ω) - N s (U d ω))) =
          fun ω ↦ (g (stopPath s (U d ω)) * (N t (U d ω) - Mq t ω)
              - g (stopPath s (U d ω)) * (N s (U d ω) - Mq s ω))
            + (g (stopPath s (U d ω)) * Mq t ω - g (stopPath s (U d ω)) * Mq s ω) := by
        funext ω
        ring
      rw [he, integral_add (by exact h3.sub h4') (by exact h1.sub h2), integral_sub h3 h4',
        integral_sub h1 h2, hMqs, sub_self, add_zero]
    have hbound (r : ℝ≥0) (hr : r ≤ T) :
        |∫ ω, g (stopPath s (U d ω)) * (N r (U d ω) - Mq r ω) ∂Q| ≤
          ‖g‖ * (Real.sqrt d.1 * (2 * c * KΦ + 3 * c ^ 2 + KW)) := by
      have h1 : Integrable (fun ω ↦ 2 * c * |Φ r (U d ω)| + 3 * c ^ 2) Q :=
        ((hΦi r hr).const_mul _).add (integrable_const _)
      have h2 : Integrable (fun ω ↦ 2 * c * |Φ r (U d ω)| + 3 * c ^ 2 + W ω) Q := h1.add hWi
      refine (hZle g s d (h2.const_mul _) (hDb r hr)).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [integral_const_mul, integral_add h1 hWi,
        integral_add ((hΦi r hr).const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left (hΦ1 r hr) (by positivity : (0 : ℝ) ≤ 2 * c)
      linarith only [h3, hWle]
    rw [hsplit]
    refine (abs_sub _ _).trans ((add_le_add (hbound t ht) (hbound s hs)).trans_eq ?_)
    ring
  -- the limit law is carried by nonnegative paths from `v₀`
  have hPprob : IsProbabilityMeasure P := by rw [hP]; infer_instance
  let F : Set C(Icc (0 : ℝ≥0) T, ℝ) := {w | (∀ r, 0 ≤ w r) ∧ w (clampT T 0) = v₀}
  have hFc : IsClosed F := by
    have h1 : IsClosed {w : C(Icc (0 : ℝ≥0) T, ℝ) | ∀ r, 0 ≤ w r} := by
      rw [setOf_forall]
      exact isClosed_iInter fun r ↦ isClosed_le continuous_const (continuous_eval_const r)
    exact h1.inter (isClosed_eq (continuous_eval_const _) continuous_const)
  have hPF : ∀ᵐ w ∂P, w ∈ F := by
    have h1 (n : ℕ) : (ν n : Measure C(Icc (0 : ℝ≥0) T, ℝ)) F = 1 := by
      change Q.map (U (δ n)) F = 1
      rw [Measure.map_apply (hUm _) hFc.measurableSet]
      have h : ∀ᵐ ω ∂Q, ω ∈ U (δ n) ⁻¹' F := by
        filter_upwards [hdec (δ n)] with ω ⟨h1', h2, h3⟩
        refine ⟨fun r ↦ ?_, ?_⟩
        · rw [hU]
          exact h2 _ r.2.2
        · rw [hUe, min_eq_left zero_le, h3]
      rw [← measure_univ (μ := Q)]
      exact measure_congr (eventuallyEq_univ.2 h)
    have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hFc
    simp only [Function.comp_apply, h1, limsup_const] at h
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hFc.measurableSet).2 (le_antisymm prob_le_one h)
  -- the martingale, its bracket and Doob's representation
  let 𝒢 := pathFiltration T
  let Mf (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ := Φ (min t T) w
  let Nf (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ := N (min t T) w
  have hMad : StronglyAdapted 𝒢 Mf := fun t ↦ stronglyMeasurable_pathFiltration
    (hΦc _).measurable fun w ↦ hΦs (min_le_left _ _) w
  have hNad : StronglyAdapted 𝒢 Nf := fun t ↦ stronglyMeasurable_pathFiltration
    (hNc _).measurable fun w ↦ by
      change Φ (min t T) (stopPath t w) ^ 2 - A (min t T) (stopPath t w) = _
      rw [hΦs (min_le_left _ _), hAs (min_le_left _ _)]
  have hmin (t : ℝ≥0) : min (min t T) T = min t T := min_eq_left (min_le_right _ _)
  have hMmart : Martingale Mf 𝒢 P := by
    refine martingale_of_forall_integral_eq hMad
      (fun t ↦ (hΦL2 _ (min_le_right _ _)).integrable one_le_two)
      (fun t ↦ by simp only [Mf, hmin]) fun s t hst ht g ↦ ?_
    simpa only [Mf, min_eq_left ht, min_eq_left (hst.trans ht)] using hΦ0 g s t hst ht
  have hNmart : Martingale Nf 𝒢 P := by
    refine martingale_of_forall_integral_eq hNad
      (fun t ↦ (hNL2 _ (min_le_right _ _)).integrable one_le_two)
      (fun t ↦ by simp only [Nf, hmin]) fun s t hst ht g ↦ ?_
    simpa only [Nf, min_eq_left ht, min_eq_left (hst.trans ht)] using hN0 g s t hst ht
  have hΦtc (w : C(Icc (0 : ℝ≥0) T, ℝ)) : Continuous fun t ↦ Mf t w := by
    let f (s : ℝ≥0) := w (clampT T s) - w (clampT T 0)
    have h1 : ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, f (t - u) ∂L) (Icc 0 T) :=
      continuousOn_fractionalResolvent_path hα₁ ((hec w).sub continuous_const).continuousOn
        (sub_self _)
    have h2 : Continuous fun t ↦ ∫ s in Ioc 0 t, κ * (θ - w (clampT T s)) ∂timeMeasure := by
      have hc : Continuous fun s ↦ κ * (θ - w (clampT T s)) :=
        continuous_const.mul (continuous_const.sub (hec w))
      have h := Volterra.continuous_kernel_integral (k := fun _ ↦ 1) measurable_const
        (fun S ↦ by
          have := htfin S
          exact integrable_const _) hc
      simpa only [one_mul] using h
    exact (h1.comp_continuous (continuous_id.min continuous_const)
      fun t ↦ ⟨zero_le, min_le_right _ _⟩).sub
      (h2.comp (continuous_id.min continuous_const))
  have hAtc (w : C(Icc (0 : ℝ≥0) T, ℝ)) : Continuous fun t ↦ A (min t T) w := by
    have h := Volterra.continuous_kernel_integral (k := fun _ ↦ 1) measurable_const
      (fun S ↦ by
        have := htfin S
        exact integrable_const _)
      (continuous_const.mul ((hec w).max continuous_const) :
        Continuous fun s ↦ ξ ^ 2 * max (w (clampT T s)) 0)
    simp only [one_mul] at h
    exact h.comp (continuous_id.min continuous_const)
  let Y (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ := ξ * Real.sqrt (w (clampT T t))
  have hYad : StronglyAdapted 𝒢 Y := fun t ↦ stronglyMeasurable_pathFiltration
    (continuous_const.mul (continuous_eval_const (clampT T t)).sqrt).measurable fun w ↦ by
      change ξ * Real.sqrt (stopPath t w (clampT T t)) = _
      rw [ext_stopPath le_rfl]
  have hYc (w : C(Icc (0 : ℝ≥0) T, ℝ)) : Continuous fun t ↦ Y t w :=
    continuous_const.mul (hec w).sqrt
  let σm (t : ℝ≥0) (w : C(Icc (0 : ℝ≥0) T, ℝ)) : ℝ := (Iic T).indicator (fun s ↦ Y s w) t
  have hσmp (T' : ℝ≥0) : PathwiseSquareIntegrable 𝒢 T' σm := by
    have hY := PathwiseSquareIntegrable.ofContinuous (T := T') hYad hYc
    refine ⟨?_, fun w ↦ ?_⟩
    · let : MeasurableSpace (ℝ≥0 × C(Icc (0 : ℝ≥0) T, ℝ)) := 𝒢.predictable
      have hS : MeasurableSet (Prod.fst ⁻¹' Iic T : Set (ℝ≥0 × C(Icc (0 : ℝ≥0) T, ℝ))) :=
        (WienerIntegralIto.measurable_fst_predictable 𝒢) measurableSet_Iic
      have he : Function.uncurry σm = (Prod.fst ⁻¹' Iic T).indicator (Function.uncurry Y) := rfl
      change StronglyMeasurable (Function.uncurry σm)
      rw [he]
      exact StronglyMeasurable.indicator hY.predictable hS
    · have he : (fun s ↦ σm s w ^ 2) = (Iic T).indicator fun s ↦ Y s w ^ 2 := by
        funext s
        by_cases hs : s ∈ Iic T
        · simp only [σm, indicator_of_mem hs]
        · simp only [σm, indicator_of_notMem hs, zero_pow two_ne_zero]
      rw [he]
      exact (hY.integrable_sq w).indicator measurableSet_Iic
  have hbr : driftPath (fun s w ↦ ∑ _k : Unit, σm s w * σm s w) = fun t w ↦ A (min t T) w := by
    funext t w
    have he : (fun s ↦ ∑ _k : Unit, σm s w * σm s w) =
        (Iic T).indicator fun s ↦ ξ ^ 2 * max (w (clampT T s)) 0 := by
      funext s
      rw [Fintype.sum_unique]
      by_cases hs : s ∈ Iic T
      · simp only [σm, Y, indicator_of_mem hs]
        rw [← sq, mul_pow, Real.sq_sqrt']
      · simp only [σm, indicator_of_notMem hs, mul_zero]
    rw [driftPath, he, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
  have hbracket : HasMatrixBracket 𝒢 P (fun _ : Unit ↦ Mf) (fun _ _ : Unit ↦ σm) := by
    refine ⟨fun _ ↦ hMad, fun _ w ↦ hΦtc w, fun _ w ↦ ?_, fun _ ↦
      Martingale.IsLocalMartingale hMmart fun w ↦ (hΦtc w).isCadlag,
      fun _ _ T' ↦ hσmp T', fun _ _ ↦ ?_⟩
    · simp only [Mf, Φ, min_eq_left (zero_le (a := T)), Ioc_self, Measure.restrict_empty,
        integral_zero_measure, sub_self]
    · have he : (fun t w ↦ Mf t w * Mf t w
          - driftPath (fun s w ↦ ∑ _k : Unit, σm s w * σm s w) t w) = Nf := by
        funext t w
        rw [hbr, ← sq]
      rw [he]
      exact Martingale.IsLocalMartingale hNmart fun w ↦
        (((hΦtc w).pow 2).sub (hAtc w)).isCadlag
  obtain ⟨Ω₁, _, P₁, _, 𝓕₁, π, hπ, -, hmeas, -, B₁, hB₁, hσ₁, hB₁c, -, hrep⟩ :=
    hbracket.exists_extension
  -- the solution on the extended space
  let V (t : ℝ≥0) (z : Ω₁) : ℝ := π z (clampT T t)
  have hVc (z : Ω₁) : Continuous fun t ↦ V t z := hec (π z)
  have hVad : StronglyAdapted 𝓕₁ V := fun t ↦ by
    have h : StronglyMeasurable[𝒢 t] fun w : C(Icc (0 : ℝ≥0) T, ℝ) ↦ w (clampT T t) :=
      stronglyMeasurable_pathFiltration (continuous_eval_const _).measurable fun w ↦
        ext_stopPath le_rfl w
    exact (h.measurable.comp (hmeas t)).stronglyMeasurable
  have hVm (t : ℝ≥0) : Measurable (V t) :=
    (continuous_eval_const (clampT T t)).measurable.comp hπ.measurable
  have hVF : ∀ᵐ z ∂P₁, π z ∈ F := hπ.quasiMeasurePreserving.ae hPF
  have hVM (t : ℝ≥0) : ∫⁻ z, ‖V t z‖ₑ ^ (4 : ℝ) ∂P₁ ≤ M4 := by
    have hm : Measurable fun w : C(Icc (0 : ℝ≥0) T, ℝ) ↦ ‖w (clampT T t)‖ₑ ^ (4 : ℝ) :=
      ((continuous_eval_const _).measurable.eNorm).pow_const _
    rw [hπ.lintegral_comp hm]
    have h := lintegral_enorm_sq_le_of_tendsto hlim
      (φ := fun w : C(Icc (0 : ℝ≥0) T, ℝ) ↦ w (clampT T t) ^ 2) (C := M4)
      ((continuous_eval_const _).pow 2) fun n ↦ by
        have hm2 : Measurable fun w : C(Icc (0 : ℝ≥0) T, ℝ) ↦ ‖w (clampT T t) ^ 2‖ₑ ^ 2 :=
          (((continuous_eval_const _).measurable.pow_const 2).eNorm).pow_const _
        rw [Function.comp_apply, hlaw _ _ hm2]
        simp only [hsqsq]
        exact hUX _ t
    simpa only [hsqsq] using h
  -- the stochastic convolution equation
  have hKm := measurable_fractionalKernel α
  have hK2 (t : ℝ≥0) : Integrable (fun s ↦ fractionalKernel α (t - s) ^ 2) (timeMeasureT t) := by
    have h := integrableOn_sq_rpow_kernel (H := α - 1 / 2) (by linarith only [hα])
      (Real.Gamma α)⁻¹ t
    have he : (fun s : ℝ≥0 ↦ ((Real.Gamma α)⁻¹ * (s : ℝ) ^ (α - 1 / 2 - 1 / 2)) ^ 2) =
        fun s ↦ fractionalKernel α s ^ 2 := by
      funext s
      rw [fractionalKernel, inv_mul_eq_div, show α - 1 / 2 - 1 / 2 = α - 1 by ring]
    rw [he] at h
    exact (measurePreserving_sub_left_timeMeasure t).integrable_comp_of_integrable h
  have hKY (t : ℝ≥0) (f : ℝ≥0 → Ω₁ → ℝ) (hf : StronglyMeasurable[𝓕₁.predictable]
      (Function.uncurry f)) (hfb : ∀ z, ∀ s, |f s z| ≤ |Y s (π z)|) :
      PathwiseSquareIntegrable 𝓕₁ t fun s z ↦ fractionalKernel α (t - s) * f s z := by
    refine ⟨?_, fun z ↦ ?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω₁) := 𝓕₁.predictable
      have hk : Measurable fun p : ℝ≥0 × Ω₁ ↦ fractionalKernel α (t - p.1) :=
        (hKm.comp (measurable_const.sub measurable_id)).comp
          (WienerIntegralIto.measurable_fst_predictable 𝓕₁)
      exact hk.stronglyMeasurable.mul hf
    · obtain ⟨N', hN'⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
        ((hYc (π z)).pow 2).continuousOn
      have hfm : Measurable fun s ↦ f s z := by
        have h : Measurable[𝓕₁.predictable] (Function.uncurry f) := hf.measurable
        exact (h.mono 𝓕₁.predictable_le_prod le_rfl).comp (measurable_id.prodMk measurable_const)
      simp only [mul_pow]
      refine (hK2 t).mul_bdd (c := N') (hfm.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (sq_le_sq.2 (hfb z s)).trans ((le_abs_self _).trans ?_)
      exact hN' s (Ioc_subset_Icc_self hs)
  have hYp : StronglyMeasurable[𝓕₁.predictable] (Function.uncurry fun s z ↦ Y s (π z)) := by
    have had : StronglyAdapted 𝓕₁ fun s z ↦ Y s (π z) := fun t ↦
      (continuous_const.mul continuous_id.sqrt).comp_stronglyMeasurable (hVad t)
    exact had.isStronglyPredictable_of_leftContinuous fun z _ ↦
      (hYc (π z)).continuousWithinAt
  let gm (p : ℝ≥0 × Ω₁) : ℝ := σm p.1 (π p.2)
  have hg'p : PathwiseSquareIntegrable 𝓕₁ T fun s z ↦ gm (s, z) := hσ₁ () () T
  have hgm : Measurable[𝓕₁.predictable] gm := hg'p.predictable.measurable
  have hgb (z : Ω₁) (s : ℝ≥0) : |gm (s, z)| ≤ |Y s (π z)| := by
    by_cases hs : s ∈ Iic T
    · simp only [gm, σm, indicator_of_mem hs, le_refl]
    · simp only [gm, σm, indicator_of_notMem hs, abs_zero, abs_nonneg]
  have hP₁ (t : ℝ≥0) : PathwiseSquareIntegrable 𝓕₁ t
      fun s z ↦ fractionalKernel α (t - s) * gm (s, z) :=
    hKY t (fun s z ↦ gm (s, z)) hg'p.predictable fun z s ↦ hgb z s
  have hgM : ∀ s ∈ Ioc 0 T, ∫⁻ z, ‖gm (s, z)‖ₑ ^ 2 ∂P₁ ≤ (Mσ.toNNReal : ℝ≥0∞) := by
    intro s _
    rw [ENNReal.coe_toNNReal hMσ]
    have h1 (z : Ω₁) : ‖gm (s, z)‖ₑ ^ 2 ≤ ‖ξ‖ₑ ^ 2 * (1 + ‖V s z‖ₑ ^ (4 : ℝ)) := by
      have h2 : ‖gm (s, z)‖ₑ ≤ ‖ξ‖ₑ * ‖Real.sqrt (V s z)‖ₑ := by
        rw [← enorm_mul]
        exact enorm_le_iff_norm_le.2 (hgb z s)
      refine (pow_le_pow_left' h2 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul' le_rfl ?_
      have h3 : ‖Real.sqrt (V s z)‖ₑ ^ 2 ≤ ‖V s z‖ₑ := by
        rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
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
  set κK : ℝ≥0∞ := ∫⁻ r in Ioc 0 T, ‖fractionalKernel α r‖ₑ ∂timeMeasure with hκK
  have hκKtop : κK ≠ ∞ := (integrableOn_fractionalKernel hα0 T).2.ne
  set CD : ℝ≥0∞ := κK ^ (4 : ℝ) * CG with hCD
  set CZ : ℝ≥0∞ := 8 * (8 * (M4 + M4) + CD) with hCZ
  have hCDtop : CD ≠ ∞ := ENNReal.mul_ne_top (hr4 hκKtop) hCGtop
  have hCZtop : CZ ≠ ∞ := ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hM4, hM4⟩), hCDtop⟩)
  have hZ4 (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ z, ‖Z t z‖ₑ ^ (4 : ℝ) ∂P₁ ≤ CZ := by
    let G (s : ℝ≥0) (z : Ω₁) : ℝ≥0∞ := ‖κ‖ₑ * (‖θ‖ₑ + ‖V s z‖ₑ)
    have hGm : Measurable (Function.uncurry G) :=
      (measurable_const.add
        (measurable_uncurry_of_continuous_of_measurable hVc hVm).eNorm).const_mul _
    have hG4 (s : ℝ≥0) : ∫⁻ z, G s z ^ (4 : ℝ) ∂P₁ ≤ CG := by
      simp only [G, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
      rw [lintegral_const_mul' _ _ (hr4 eNorm_ne_top)]
      refine mul_le_mul' le_rfl ((lintegral_mono fun z ↦ hadd4 _ _).trans ?_)
      rw [lintegral_const_mul' _ _ h8, lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one]
      exact mul_le_mul' le_rfl (add_le_add le_rfl (hVM s))
    have hw : Measurable fun s ↦ ‖fractionalKernel α (t - s)‖ₑ :=
      (hKm.comp (measurable_const.sub measurable_id)).eNorm
    have hD4 : ∫⁻ z, (∫⁻ s in Ioc 0 t, ‖fractionalKernel α (t - s)‖ₑ * G s z ∂timeMeasure)
        ^ (4 : ℝ) ∂P₁ ≤ CD := by
      have := htfin t
      refine (lintegral_rpow_four_weighted_le hw hGm (ae_of_all _ hG4)).trans ?_
      refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl
      rw [(measurePreserving_sub_left_timeMeasure t).lintegral_comp hKm.eNorm]
      exact lintegral_mono_set (Ioc_subset_Ioc_right ht)
    have hpt (z : Ω₁) : ‖Z t z‖ₑ ≤ (‖V t z‖ₑ + ‖V 0 z‖ₑ) +
        ∫⁻ s in Ioc 0 t, ‖fractionalKernel α (t - s)‖ₑ * G s z ∂timeMeasure := by
      refine eNorm_sub_le.trans (add_le_add eNorm_sub_le ?_)
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s ↦ ?_)
      simp only [G, b, enorm_mul]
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
  have hres (t : ℝ≥0) (ht : t ≤ T) :
      (fun z ↦ ∫ u in Ioc 0 t, Z (t - u) z ∂L) =ᵐ[P₁]
        localItoMod (hB₁.filtered ()) hg'p t := by
    filter_upwards [hVF, hrep T ()] with z hz h
    have := hLfin t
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
    change (∫ u, (V (t - u) z - V 0 z) - D (t - u) z ∂L.restrict (Ioc 0 t)) = Mf t (π z)
    have h1 : Integrable (fun u ↦ V (t - u) z - V 0 z) (L.restrict (Ioc 0 t)) :=
      hint (f := fun s ↦ V s z - V 0 z) ((hVc z).sub continuous_const)
    have h2 : Integrable (fun u ↦ D (t - u) z) (L.restrict (Ioc 0 t)) := hint (hDc z)
    rw [integral_sub h1 h2, hdrift]
    simp only [Mf, min_eq_left ht]
    rfl
  have hconv := ae_eq_localItoMod_of_integral_fractionalResolvent (hB₁.filtered ())
    (hB₁c ()) hα hα₁ hgm hgM hZm hZc hZ0 hCZtop hZ4 hg'p (fun t _ ↦ hP₁ t) hres
  -- the solution
  have hdiff (t : ℝ≥0) : PathwiseSquareIntegrable 𝓕₁ t
      fun s z ↦ fractionalKernel α (t - s) * Y s (π z) :=
    hKY t (fun s z ↦ Y s (π z)) hYp fun _ _ ↦ le_rfl
  refine ⟨Ω₁, _, P₁, inferInstance, 𝓕₁, B₁, hB₁, fun t z _ ↦ V t z, hB₁c, ?_, ?_, M4, hM4,
    hVM⟩
  swap
  · filter_upwards [hVF] with z hz
    refine ⟨fun t ↦ hz.1 _, hz.2⟩
  refine
    { adapted := fun t ↦ (measurable_pi_iff.2 fun _ ↦ (hVad t).measurable).stronglyMeasurable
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
  · filter_upwards [hconv t ht, hVF, localItoMod_congr (hB₁.filtered ()) (hB₁c ())
      (hP₁ t) (hdiff t) (ae_of_all _ fun z ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsT : s ∈ Iic T := hs.2.trans ht
        simp only [gm, σm, indicator_of_mem hsT])] with z h1 hz h2 i
    rw [Fintype.sum_unique]
    have h3 := h1.trans (h2 t le_rfl).symm
    have h0 : V 0 z = v₀ := hz.2
    change V t z = v₀ + D t z + localItoMod (hB₁.filtered ()) (hdiff t) t z
    rw [← h3, ← h0]
    simp only [Z]
    ring

end MathFinLib.Heston

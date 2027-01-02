/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Probability.Gaussian.AverageCrossing
public import MathFinLib.Probability.Laws.AveragedLoss
public import MathFinLib.Risk.ConvexOrderSums
public import MathFinLib.Risk.Credit.OneFactorCopula
public import MathFinLib.Risk.Credit.TrancheLoss

/-!
# One default probability for each rating grade

A bank often gives every loan of a rating grade the average default probability of the grade. In
the one-factor Gaussian threshold model, loan `i` of size `e i` defaults when
`√ρᵢ F + √(1 − ρᵢ) εᵢ ≤ Φ⁻¹(πᵢ)`. Suppose that the loans of a grade have the same size and the same
asset correlation; both may differ between grades. This module proves that grade averages are then
on the safe side for every convex measure of the portfolio loss, and that they are not for the
probability of a loss:

* the loss with the true default probabilities is below the loss with the grade averages in convex
  order (`convexOrder_oneFactorLoss_gradeMean`), so stop-loss premiums, expected shortfall at every
  level and the expected loss of the most senior tranche are not understated;
* the expected loss of the equity tranche is overstated by the true probabilities and understated
  by the averages: `integral_equityTranche_gradeMean_le`;
* with two independent loans at 20% and 60%, a loss has probability 68%, and 64% at the average
  40% (`measureReal_loss_pos_two_loans`).

The proof has two steps. Given the factor, defaults are independent, and replacing the conditional
default probabilities of a grade by their average does not lower a convex mean loss
(`lossMean_le_gradeMean`). The conditional default probability at the average `π` is a different
function of the factor: it has the same mean and crosses the average conditional probability once,
from above (`gradeMean_oneFactorPD_crossing`), so it moves with the factor more strongly and raises
the convex mean loss again (`integral_lossMean_le_of_crossing`).

## Main definitions

* `oneFactorLoss e ρ π F ε`: the portfolio loss, the total size of the loans in default.

## Main results

* `integral_comp_oneFactorLoss`: the mean of any function of the loss is a Gaussian mixture of
  means over independent defaults.
* `integral_comp_oneFactorLoss_le_gradeMean`, `convexOrder_oneFactorLoss_gradeMean`: grade averages
  raise the loss in convex order.
* `expectedShortfall_oneFactorLoss_le_gradeMean`: the same for expected shortfall.
* `integral_seniorTranche_le_gradeMean`, `integral_equityTranche_gradeMean_le`: tranches.
* `measureReal_loss_pos_two_loans`: the probability of a loss can be understated.

## References

* [O. Vasicek, *Loan portfolio value*][Vasicek2002]
* [J. Ansari and E. Lütkebohmert, *Robust Bernoulli mixture models for credit portfolio
  risk*][AnsariLutkebohmert2026]: convex order of mixtures with the same default probabilities.
* [S. G. Hanson, M. H. Pesaran and T. Schuermann, *Firm heterogeneity and credit risk
  diversification*][HansonPesaranSchuermann2008]: in large portfolios, ignoring differences between
  default thresholds overstates risk.
* [W. Hoeffding, *On the distribution of the number of successes in independent
  trials*][Hoeffding1956]

## Tags

rating grade, probability of default, pooling, heterogeneous portfolio, one-factor Gaussian model,
Vasicek model, convex order, expected shortfall, stop-loss, CDO tranche, MSC 91G40, MSC 60E15,
JEL G32, JEL G21
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]
  {e ρ π : ι → ℝ} {F : Ω → ℝ} {ε : ι → Ω → ℝ} {φ : ℝ → ℝ} {b : ι → κ}

/-! ### The portfolio loss -/

/-- The **portfolio loss** of the one-factor Gaussian threshold model: the total size `e i` of the
loans with `√ρᵢ F + √(1 − ρᵢ) εᵢ ≤ Φ⁻¹(πᵢ)`. -/
noncomputable def oneFactorLoss (e ρ π : ι → ℝ) (F : Ω → ℝ) (ε : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, if √(ρ i) * F ω + √(1 - ρ i) * ε i ω ≤ PhiInv (π i) then e i else 0

omit mΩ in
lemma oneFactorLoss_nonneg (he : ∀ i, 0 ≤ e i) (ω : Ω) : 0 ≤ oneFactorLoss e ρ π F ε ω :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [he i, le_rfl]

omit mΩ in
lemma oneFactorLoss_le_sum (he : ∀ i, 0 ≤ e i) (ω : Ω) :
    oneFactorLoss e ρ π F ε ω ≤ ∑ i, e i :=
  Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [le_rfl, he i]

/-- The default indicator of loan `i` as a function of its own draw `t`, at the factor `z`. -/
private noncomputable def defaultInd (ρ π : ι → ℝ) (i : ι) (z t : ℝ) : ℝ :=
  if √(ρ i) * z + √(1 - ρ i) * t ≤ PhiInv (π i) then 1 else 0

omit [Fintype ι] in
private lemma defaultInd_mem (i : ι) (z t : ℝ) : defaultInd ρ π i z t ∈ Icc 0 1 := by
  unfold defaultInd
  split_ifs <;> simp

omit [Fintype ι] in
private lemma measurable_defaultInd {E : Type*} [MeasurableSpace E] (i : ι) {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ defaultInd ρ π i (f x) (g x) :=
  Measurable.ite (measurableSet_le ((hf.const_mul _).add (hg.const_mul _)) measurable_const)
    measurable_const measurable_const

omit mΩ in
private lemma comp_oneFactorLoss [DecidableEq ι] (ω : Ω) :
    φ (oneFactorLoss e ρ π F ε ω) =
      lossMean φ e (fun i ↦ defaultInd ρ π i (F ω) (ε i ω)) Finset.univ 0 := by
  rw [lossMean_of_zero_or_one (fun i ↦ by unfold defaultInd; split_ifs <;> simp), zero_add]
  simp only [defaultInd, ite_mul, one_mul, zero_mul, oneFactorLoss]

omit [Fintype ι] in
/-- Given the factor, loan `i` defaults with probability `oneFactorPD (π i) (ρ i)`. -/
private lemma integral_defaultInd (hρ1 : ∀ i, ρ i < 1) (i : ι) (z : ℝ) :
    ∫ t, defaultInd ρ π i z t ∂gaussianReal 0 1 = oneFactorPD (π i) (ρ i) z := by
  have h (t : ℝ) : defaultInd ρ π i z t =
      (Iic ((PhiInv (π i) - √(ρ i) * z) / √(1 - ρ i))).indicator 1 t := by
    simp only [defaultInd, oneFactor_asset_le_iff (hρ1 i), indicator, mem_Iic, Pi.one_apply]
  simp_rw [h]
  rw [integral_indicator_one measurableSet_Iic, oneFactorPD, Phi_def, measureReal_def]

/-- The joint law of the factor and the individual terms is the product law. -/
private lemma hasLaw_factor_prodMk [IsProbabilityMeasure P] (hF : HasLaw F (gaussianReal 0 1) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) (hεind : iIndepFun ε P)
    (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) :
    HasLaw (fun ω ↦ (F ω, fun i ↦ ε i ω))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) P := by
  have hvec : AEMeasurable (fun ω i ↦ ε i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hε i).aemeasurable
  refine ⟨hF.aemeasurable.prodMk hvec, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hvec).1 hFε, hF.map_eq,
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hε i).aemeasurable).1 hεind]
  congr 1
  exact congrArg Measure.pi (funext fun i ↦ (hε i).map_eq)

/-- **The loss is a mixture over the factor.** In the one-factor Gaussian threshold model with
sizes `e i`, default probabilities `π i` and asset correlations `ρ i < 1`, the mean of any function
of the portfolio loss is the Gaussian integral of its mean over independent defaults with the
conditional default probabilities. -/
theorem integral_comp_oneFactorLoss [DecidableEq ι] [IsProbabilityMeasure P]
    (hF : HasLaw F (gaussianReal 0 1) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P)
    (hεind : iIndepFun ε P) (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hρ1 : ∀ i, ρ i < 1) :
    ∫ ω, φ (oneFactorLoss e ρ π F ε ω) ∂P =
      ∫ z, lossMean φ e (fun i ↦ oneFactorPD (π i) (ρ i) z) Finset.univ 0 ∂gaussianReal 0 1 := by
  have hint := integrable_lossMean (φ := φ) (e := e)
    (μ := (gaussianReal 0 1).prod (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (q := fun i (x : ℝ × (ι → ℝ)) ↦ defaultInd ρ π i x.1 (x.2 i))
    (fun i ↦ measurable_defaultInd i measurable_fst ((measurable_pi_apply i).comp measurable_snd))
    (fun i x ↦ defaultInd_mem i _ _) Finset.univ 0
  have h1 := (hasLaw_factor_prodMk hF hε hεind hFε).integral_comp hint.aestronglyMeasurable
  simp only [Function.comp_def] at h1
  simp_rw [comp_oneFactorLoss (φ := φ)]
  rw [h1, integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  beta_reduce
  rw [integral_lossMean_pi (r := fun i t ↦ defaultInd ρ π i z t)
    (fun i ↦ measurable_defaultInd i measurable_const measurable_id)
    (fun i t ↦ defaultInd_mem i z t)]
  exact lossMean_congr (fun i _ ↦ integral_defaultInd hρ1 i z) 0

lemma aemeasurable_oneFactorLoss (hF : AEMeasurable F P) (hε : ∀ i, AEMeasurable (ε i) P) :
    AEMeasurable (oneFactorLoss e ρ π F ε) P := by
  have hg : Measurable fun x : ℝ × (ι → ℝ) ↦
      ∑ i, if √(ρ i) * x.1 + √(1 - ρ i) * x.2 i ≤ PhiInv (π i) then e i else 0 :=
    Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_le ((measurable_fst.const_mul _).add
        (((measurable_pi_apply i).comp measurable_snd).const_mul _)) measurable_const)
      measurable_const measurable_const
  exact hg.comp_aemeasurable (hF.prodMk (AEMeasurable.of_eval hε))

/-- A continuous function of the portfolio loss is integrable. -/
lemma integrable_comp_oneFactorLoss [IsFiniteMeasure P] (he : ∀ i, 0 ≤ e i)
    (hF : AEMeasurable F P) (hε : ∀ i, AEMeasurable (ε i) P) (hφ : Continuous φ) :
    Integrable (fun ω ↦ φ (oneFactorLoss e ρ π F ε ω)) P := by
  have hm := aemeasurable_oneFactorLoss (e := e) (ρ := ρ) (π := π) hF hε
  refine (integrable_map_measure hφ.aestronglyMeasurable hm).1
    (integrable_of_ae_mem_Icc hφ (a := 0) (b := ∑ i, e i) ?_)
  exact (ae_map_iff (p := fun x ↦ x ∈ Icc 0 (∑ i, e i)) hm measurableSet_Icc).2
    (ae_of_all _ fun ω ↦ ⟨oneFactorLoss_nonneg he ω, oneFactorLoss_le_sum he ω⟩)

/-! ### Grade averages -/

/-- **Single crossing.** Once the conditional default probability at the grade average of `π` is
below the grade average of the conditional default probabilities, it stays at or below it for every
larger value of the factor. The correlation must be the same within a grade. -/
theorem gradeMean_oneFactorPD_crossing [DecidableEq κ] (hρb : ∀ i j, b i = b j → ρ i = ρ j)
    (i : ι) {z z' : ℝ} (hz : z ≤ z')
    (h : oneFactorPD (gradeMean b π i) (ρ i) z ≤
      gradeMean b (fun j ↦ oneFactorPD (π j) (ρ j) z) i) :
    oneFactorPD (gradeMean b π i) (ρ i) z' ≤
      gradeMean b (fun j ↦ oneFactorPD (π j) (ρ j) z') i := by
  have hpd (p y : ℝ) : oneFactorPD p (ρ i) y =
      Phi (PhiInv p / √(1 - ρ i) - √(ρ i) * y / √(1 - ρ i)) := by
    rw [oneFactorPD, sub_div]
  have hmean (y : ℝ) : gradeMean b (fun j ↦ oneFactorPD (π j) (ρ j) y) i =
      (∑ j with b j = b i, Phi (PhiInv (π j) / √(1 - ρ i) - √(ρ i) * y / √(1 - ρ i))) /
        ({j | b j = b i} : Finset ι).card := by
    rw [gradeMean]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hρb j i (by simpa using hj), hpd]
  rw [hpd, hmean, le_div_iff₀' (card_grade_pos b i)] at h ⊢
  refine sum_Phi_sub_crossing _ _ ?_ h
  gcongr

section Model

variable [DecidableEq κ] [IsProbabilityMeasure P]

/-- **Grade averages are safe for convex loss measures.** In the one-factor Gaussian threshold
model let all loans of a grade have the same size and the same asset correlation. Giving every loan
the average default probability of its grade does not lower the mean of a convex function of the
portfolio loss. -/
theorem integral_comp_oneFactorLoss_le_gradeMean (hF : HasLaw F (gaussianReal 0 1) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) (hεind : iIndepFun ε P)
    (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hπ : ∀ i, π i ∈ Ioo 0 1) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i < 1) (he : ∀ i, 0 ≤ e i) (heb : ∀ i j, b i = b j → e i = e j)
    (hρb : ∀ i j, b i = b j → ρ i = ρ j) (hφ : ConvexOn ℝ univ φ) :
    ∫ ω, φ (oneFactorLoss e ρ π F ε ω) ∂P ≤
      ∫ ω, φ (oneFactorLoss e ρ (gradeMean b π) F ε ω) ∂P := by
  classical
  rw [integral_comp_oneFactorLoss hF hε hεind hFε hρ1,
    integral_comp_oneFactorLoss hF hε hεind hFε hρ1]
  have hI (p r z : ℝ) : oneFactorPD p r z ∈ Icc 0 1 := ⟨Phi_nonneg _, Phi_le_one _⟩
  have hanti (p r : ℝ) : Antitone (oneFactorPD p r) := fun z z' hz ↦
    strictMono_Phi.monotone (by gcongr)
  have hqm (i : ι) : Measurable fun z ↦ gradeMean b (fun j ↦ oneFactorPD (π j) (ρ j) z) i :=
    (Finset.measurable_fun_sum _ fun j _ ↦ measurable_oneFactorPD _ _).div_const _
  have hpi (j : ι) : Integrable (oneFactorPD (π j) (ρ j)) (gaussianReal 0 1) :=
    Integrable.of_bound (measurable_oneFactorPD _ _).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hI _ _ z).1]; exact (hI _ _ z).2)
  -- given the factor, replace the conditional default probabilities by their grade averages
  have h1 : ∫ z, lossMean φ e (fun i ↦ oneFactorPD (π i) (ρ i) z) Finset.univ 0
        ∂gaussianReal 0 1 ≤
      ∫ z, lossMean φ e (fun i ↦ gradeMean b (fun j ↦ oneFactorPD (π j) (ρ j) z) i)
        Finset.univ 0 ∂gaussianReal 0 1 :=
    integral_mono
      (integrable_lossMean (fun i ↦ measurable_oneFactorPD _ _) (fun i z ↦ hI _ _ z) _ _)
      (integrable_lossMean hqm (fun i z ↦ gradeMean_mem_Icc (fun j ↦ hI _ _ z) i) _ _)
      fun z ↦ lossMean_le_gradeMean hφ.incrementMono he heb (fun i ↦ hI _ _ z) 0
  -- then move to the conditional default probability at the average
  refine h1.trans (integral_lossMean_le_of_crossing hφ.incrementMono he hqm
    (fun i ↦ measurable_oneFactorPD _ _) (fun i z ↦ gradeMean_mem_Icc (fun j ↦ hI _ _ z) i)
    (fun i z ↦ hI _ _ z) (fun i z z' hz ↦ gradeMean_mono (fun j ↦ hanti _ _ hz) i)
    (fun i ↦ hanti _ _) (fun i ↦ ?_)
    (fun i z z' hz h ↦ gradeMean_oneFactorPD_crossing hρb i hz h.le) 0)
  rw [integral_oneFactorPD (gradeMean_mem_Ioo hπ i) (hρ0 i) (hρ1 i)]
  simp only [gradeMean]
  rw [integral_div, integral_finsetSum _ fun j _ ↦ hpi j]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ integral_oneFactorPD (hπ j) (hρ0 j) (hρ1 j)

/-- **Grade averages raise the portfolio loss in convex order.** -/
theorem convexOrder_oneFactorLoss_gradeMean (hF : HasLaw F (gaussianReal 0 1) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) (hεind : iIndepFun ε P)
    (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hπ : ∀ i, π i ∈ Ioo 0 1) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i < 1) (he : ∀ i, 0 ≤ e i) (heb : ∀ i j, b i = b j → e i = e j)
    (hρb : ∀ i j, b i = b j → ρ i = ρ j) :
    ConvexOrder (P.map (oneFactorLoss e ρ π F ε))
      (P.map (oneFactorLoss e ρ (gradeMean b π) F ε)) := by
  intro φ hφ _ _
  have hc : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  have hm (p : ι → ℝ) := aemeasurable_oneFactorLoss (e := e) (ρ := ρ) (π := p) hF.aemeasurable
    fun i ↦ (hε i).aemeasurable
  rw [integral_map (hm _) hc.aestronglyMeasurable, integral_map (hm _) hc.aestronglyMeasurable]
  exact integral_comp_oneFactorLoss_le_gradeMean hF hε hεind hFε hπ hρ0 hρ1 he heb hρb hφ

/-- **Grade averages do not understate expected shortfall**, at any level `α ∈ (0, 1)`. -/
theorem expectedShortfall_oneFactorLoss_le_gradeMean (hF : HasLaw F (gaussianReal 0 1) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) (hεind : iIndepFun ε P)
    (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hπ : ∀ i, π i ∈ Ioo 0 1) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i < 1) (he : ∀ i, 0 ≤ e i) (heb : ∀ i j, b i = b j → e i = e j)
    (hρb : ∀ i j, b i = b j → ρ i = ρ j) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    expectedShortfall (oneFactorLoss e ρ π F ε) P α ≤
      expectedShortfall (oneFactorLoss e ρ (gradeMean b π) F ε) P α :=
  have hi (p : ι → ℝ) := integrable_comp_oneFactorLoss (ρ := ρ) (π := p) he hF.aemeasurable
    (fun i ↦ (hε i).aemeasurable) continuous_id
  expectedShortfall_le_of_convexOrder (hi _) (hi _)
    (convexOrder_oneFactorLoss_gradeMean hF hε hεind hFε hπ hρ0 hρ1 he heb hρb) hα

/-! ### Tranches -/

private lemma convexOn_posPart_sub (c : ℝ) : ConvexOn ℝ univ fun x : ℝ ↦ (x - c)⁺ := by
  have h : ConvexOn ℝ univ fun x : ℝ ↦ x - c :=
    (convexOn_id convex_univ).sub (concaveOn_const c convex_univ)
  exact h.sup (convexOn_const 0 convex_univ)

/-- **Grade averages do not understate the expected loss of the most senior tranche** `[a, d]`,
whose detachment point `d` is at least the total size of the portfolio. -/
theorem integral_seniorTranche_le_gradeMean (hF : HasLaw F (gaussianReal 0 1) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) (hεind : iIndepFun ε P)
    (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hπ : ∀ i, π i ∈ Ioo 0 1) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i < 1) (he : ∀ i, 0 ≤ e i) (heb : ∀ i j, b i = b j → e i = e j)
    (hρb : ∀ i j, b i = b j → ρ i = ρ j) {a d : ℝ} (had : a < d) (hd : ∑ i, e i ≤ d) :
    ∫ ω, tranchePayoff a d (oneFactorLoss e ρ π F ε ω) ∂P ≤
      ∫ ω, tranchePayoff a d (oneFactorLoss e ρ (gradeMean b π) F ε ω) ∂P := by
  have h (p : ι → ℝ) (ω : Ω) : tranchePayoff a d (oneFactorLoss e ρ p F ε ω) =
      (d - a)⁻¹ * (oneFactorLoss e ρ p F ε ω - a)⁺ := by
    rw [tranchePayoff, posPart_eq_zero.2 (sub_nonpos.2 ((oneFactorLoss_le_sum he ω).trans hd)),
      sub_zero, div_eq_inv_mul]
  simp_rw [h]
  exact integral_comp_oneFactorLoss_le_gradeMean hF hε hεind hFε hπ hρ0 hρ1 he heb hρb
    ((convexOn_posPart_sub a).smul (inv_nonneg.2 (sub_pos.2 had).le))

/-- **Grade averages understate the expected loss of the equity tranche** `[0, d]`, or leave it
unchanged. -/
theorem integral_equityTranche_gradeMean_le (hF : HasLaw F (gaussianReal 0 1) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) (hεind : iIndepFun ε P)
    (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hπ : ∀ i, π i ∈ Ioo 0 1) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∀ i, ρ i < 1) (he : ∀ i, 0 ≤ e i) (heb : ∀ i j, b i = b j → e i = e j)
    (hρb : ∀ i j, b i = b j → ρ i = ρ j) {d : ℝ} (hd : 0 < d) :
    ∫ ω, tranchePayoff 0 d (oneFactorLoss e ρ (gradeMean b π) F ε ω) ∂P ≤
      ∫ ω, tranchePayoff 0 d (oneFactorLoss e ρ π F ε ω) ∂P := by
  have h (p : ι → ℝ) (ω : Ω) : tranchePayoff 0 d (oneFactorLoss e ρ p F ε ω) =
      -(d⁻¹ * ((oneFactorLoss e ρ p F ε ω - d)⁺ - oneFactorLoss e ρ p F ε ω)) := by
    rw [tranchePayoff, sub_zero, sub_zero, posPart_eq_self.2 (oneFactorLoss_nonneg he ω),
      div_eq_inv_mul]
    ring
  have hconv : ConvexOn ℝ univ fun x : ℝ ↦ d⁻¹ * ((x - d)⁺ - x) :=
    ((convexOn_posPart_sub d).sub (concaveOn_id convex_univ)).smul (inv_nonneg.2 hd.le)
  simp_rw [h]
  rw [integral_neg, integral_neg, neg_le_neg_iff]
  exact integral_comp_oneFactorLoss_le_gradeMean hF hε hεind hFε hπ hρ0 hρ1 he heb hρb hconv

end Model

/-! ### The probability of a loss -/

/-- **The probability of a loss can be understated.** Two independent loans of size 1 default with
probabilities 20% and 60%. The probability of any loss is 68%; if both get the average default
probability 40%, it is 64%. So convexity of the loss measure cannot be dropped. -/
theorem measureReal_loss_pos_two_loans [IsProbabilityMeasure P] {ε : Fin 2 → Ω → ℝ}
    (hF : HasLaw F (gaussianReal 0 1) P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P)
    (hεind : iIndepFun ε P) (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) :
    P.real {ω | 0 < oneFactorLoss 1 0 ![1 / 5, 3 / 5] F ε ω} = 17 / 25 ∧
      P.real {ω | 0 < oneFactorLoss 1 0 (gradeMean (fun _ ↦ ()) ![1 / 5, 3 / 5]) F ε ω} =
        16 / 25 := by
  have hpd {p : ℝ} (hp : p ∈ Ioo 0 1) (z : ℝ) : oneFactorPD p 0 z = p := by
    simp [oneFactorPD, Phi_PhiInv hp]
  have hmean (i : Fin 2) : gradeMean (fun _ ↦ ()) ![(1 / 5 : ℝ), 3 / 5] i = 2 / 5 := by
    simp [gradeMean, Fin.sum_univ_two]
    norm_num
  have key (p : Fin 2 → ℝ) (hp : ∀ i, p i ∈ Ioo 0 1) :
      P.real {ω | 0 < oneFactorLoss 1 0 p F ε ω} = 1 - (1 - p 0) * (1 - p 1) := by
    have hm : NullMeasurableSet {ω | 0 < oneFactorLoss 1 0 p F ε ω} P :=
      nullMeasurableSet_lt aemeasurable_const
        (aemeasurable_oneFactorLoss hF.aemeasurable fun i ↦ (hε i).aemeasurable)
    have h1 := integral_comp_oneFactorLoss (φ := (Ioi (0 : ℝ)).indicator 1) (e := 1) (ρ := 0)
      (π := p) hF hε hεind hFε (fun _ ↦ zero_lt_one)
    have h2 : (fun ω ↦ (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (oneFactorLoss 1 0 p F ε ω)) =
        {ω | 0 < oneFactorLoss 1 0 p F ε ω}.indicator 1 := by
      ext ω
      simp [indicator]
    rw [h2, integral_indicator₀ hm] at h1
    simp only [Pi.one_apply, integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
      mul_one] at h1
    rw [h1]
    have hu : (Finset.univ : Finset (Fin 2)) = insert 0 (insert 1 ∅) := by decide
    simp only [Pi.zero_apply, hpd (hp _), hu]
    rw [lossMean_insert _ _ _ (by decide), lossMean_insert _ _ _ (by decide),
      lossMean_insert _ _ _ (by decide)]
    simp [indicator]
    ring
  refine ⟨?_, ?_⟩
  · rw [key _ (by intro i; fin_cases i <;> norm_num)]
    norm_num
  · rw [key _ (fun i ↦ by rw [hmean]; norm_num), hmean, hmean]
    norm_num

end MathFinLib

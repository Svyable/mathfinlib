/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedSemistatic

/-!
# Universally measurable one-step holdings

For upper semianalytic continuation values and uniformly bounded Borel gains, a fixed candidate's
failure set at each rational cash level is analytic: some allowed prior gives positive mass to the
violation section. Comparing these rational levels with the universally measurable cash level
after projection makes candidate feasibility universally measurable. Positive cash slack lets us
choose the first feasible candidate from a countable dense sequence.

## Main results

* `Nondominated.exists_universallyMeasurable_holding_of_isUpperSemianalytic`: selects a holding
  with cash slack for an upper semianalytic continuation and universally measurable cash when an
  exact hedge exists in every fibre.
* `Nondominated.exists_universallyMeasurable_holding`: the Borel specialization.
* `Nondominated.exists_universallyMeasurable_holding_of_upperExpectation_le`: obtains the same
  selection from the local dual threshold for a Borel continuation.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], §§3–4.
* [D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time
  Case*][BertsekasShreve1978], §7.5.

## Tags

nondominated priors, superhedging, quasi-sure, measurable selection, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace MathFinLib.Nondominated

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {𝒟 : Set (X × ProbabilityMeasure Ω)} {Y : X × Ω → F} {f : X × Ω → ℝ} {c : X → ℝ}

/-- If each history admits an exact hedge of a real upper semianalytic continuation at its
universally measurable cash level, positive cash slack permits a universally measurable holding.
At each history the inequality holds almost surely under every allowed prior. -/
theorem exists_universallyMeasurable_holding_of_isUpperSemianalytic
    (h𝒟 : IsMeasurableAnalytic 𝒟) (hY : Measurable Y) (hf : IsUpperSemianalytic f)
    (hc : Measurable[universalCompletion X] c)
    {M : ℝ} (hM : ∀ p, ‖Y p‖ ≤ M)
    (hexact : ∀ a, Superhedges {P | (a, P) ∈ 𝒟} (fun ω ↦ Y (a, ω)) (fun ω ↦ f (a, ω)) (c a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → F, Measurable[universalCompletion X] H ∧
      ∀ a P, (a, P) ∈ 𝒟 →
        ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (H a) (Y (a, ω)) := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq F
  let good (a : X) (n : ℕ) : Prop :=
    ∀ P : ProbabilityMeasure Ω, (a, P) ∈ 𝒟 →
      ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (u n) (Y (a, ω))
  have hgood (n : ℕ) : MeasurableSet[universalCompletion X] {a | good a n} := by
    let g : X × Ω → ℝ := fun p ↦ inner ℝ (u n) (Y p)
    have hg : Measurable g := hY.const_inner (𝕜 := ℝ)
    let B (q : ℚ) : Set (X × Ω) := {p | (q : ℝ) + g p < f p}
    have hB (q : ℚ) : IsMeasurableAnalytic (B q) := by
      have hq : Measurable (fun p : X × Ω ↦ (q : ℝ) + g p) := measurable_const.add hg
      have hsub := hf.map (Φ := fun p r ↦ r - ((q : ℝ) + g p))
        (show Measurable (fun p : (X × Ω) × ℝ ↦ p.2 - ((q : ℝ) + g p.1)) from
          measurable_snd.sub (hq.comp measurable_fst))
        (fun _ _ _ h ↦ sub_le_sub_right h _)
      simpa only [B, sub_pos] using hsub 0
    let bad (q : ℚ) : Set X := {a | ∃ P : ProbabilityMeasure Ω, (a, P) ∈ 𝒟 ∧
      0 < (P : Measure Ω) {ω | (a, ω) ∈ B q}}
    have hbad (q : ℚ) : IsMeasurableAnalytic (bad q) :=
      (h𝒟.inter ((hB q).isUpperSemianalytic_measure_section 0)).setOf_exists
    have hcash : Measurable[universalCompletion X] (fun a ↦ c a + ε) :=
      hc.add measurable_const
    have htest (q : ℚ) : MeasurableSet[universalCompletion X] {a | c a + ε < (q : ℝ)} :=
      measurableSet_lt hcash measurable_const
    have heq : {a | good a n} = (⋃ q : ℚ, {a | c a + ε < (q : ℝ)} ∩ bad q)ᶜ := by
      ext a
      simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ha ⟨q, hq, P, hP, hpos⟩
        have hnull : (P : Measure Ω) {ω | (a, ω) ∈ B q} = 0 := by
          apply measure_eq_zero_iff_ae_notMem.mpr
          filter_upwards [ha P hP] with ω hω
          exact not_lt_of_ge (hω.trans (add_le_add_right hq.le _))
        exact hpos.ne' hnull
      · intro ha P hP
        have hq (q : ℚ) : ∀ᵐ ω ∂(P : Measure Ω), c a + ε < (q : ℝ) → (a, ω) ∉ B q := by
          by_cases hcashq : c a + ε < (q : ℝ)
          · have hnull : (P : Measure Ω) {ω | (a, ω) ∈ B q} = 0 :=
              le_antisymm (le_of_not_gt (fun hpos ↦ ha ⟨q, hcashq, P, hP, hpos⟩)) bot_le
            filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω
            exact fun _ ↦ hω
          · exact ae_of_all _ fun _ h ↦ (hcashq h).elim
        filter_upwards [ae_all_iff.mpr hq] with ω hω
        change f (a, ω) ≤ c a + ε + g (a, ω)
        by_contra! hlt
        obtain ⟨q, hqc, hqf⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr hlt)
        exact hω q hqc (lt_sub_iff_add_lt.mp hqf)
    rw [heq]
    exact (measurableSet_iUnion fun q ↦ (htest q).inter
      (hbad q).measurableSet_universalCompletion).compl
  have hsome (a : X) : ∃ n, good a n := by
    obtain ⟨θ, hθ⟩ := hexact a
    let K := max M 1
    have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
    have hYK (p : X × Ω) : ‖Y p‖ ≤ K := (hM p).trans (le_max_left _ _)
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 hu θ (ε / K) (div_pos hε hK)
    have hd : ‖θ - u n‖ * K < ε :=
      (lt_div_iff₀ hK).mp (by simpa only [dist_eq_norm] using hn)
    refine ⟨n, fun P hP ↦ ?_⟩
    filter_upwards [hθ P hP] with ω hω
    have hi : inner ℝ (θ - u n) (Y (a, ω)) < ε := calc
      inner ℝ (θ - u n) (Y (a, ω)) ≤ ‖θ - u n‖ * ‖Y (a, ω)‖ := real_inner_le_norm _ _
      _ ≤ ‖θ - u n‖ * K := mul_le_mul_of_nonneg_left (hYK _) (norm_nonneg _)
      _ < ε := hd
    rw [inner_sub_left] at hi
    linarith only [hω, hi]
  have hindex : Measurable[universalCompletion X] fun a ↦ Nat.find (hsome a) :=
    @measurable_find X (universalCompletion X) good _ hsome hgood
  exact ⟨fun a ↦ u (Nat.find (hsome a)), (measurable_of_countable u).comp hindex,
    fun a ↦ Nat.find_spec (hsome a)⟩

/-- If each history admits a holding that superhedges at its Borel cash level, then adding any
positive cash slack permits one universally measurable choice of holding. The holding depends only
on the history, and at each history the inequality holds almost surely under every allowed prior. -/
theorem exists_universallyMeasurable_holding
    (h𝒟 : IsMeasurableAnalytic 𝒟) (hY : Measurable Y) (hf : Measurable f) (hc : Measurable c)
    {M : ℝ} (hM : ∀ p, ‖Y p‖ ≤ M)
    (hexact : ∀ a, Superhedges {P | (a, P) ∈ 𝒟} (fun ω ↦ Y (a, ω)) (fun ω ↦ f (a, ω)) (c a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → F, Measurable[universalCompletion X] H ∧
      ∀ a P, (a, P) ∈ 𝒟 →
        ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (H a) (Y (a, ω)) :=
  exists_universallyMeasurable_holding_of_isUpperSemianalytic h𝒟 hY hf.isUpperSemianalytic
    (hc.mono le_universalCompletion le_rfl) hM hexact hε

/-- In nonempty, directed, arbitrage-free fibres, the extended upper expectation bound at a Borel
cash level supplies an exact fibrewise hedge for a Borel continuation. Adding positive slack then
gives a universally measurable holding for all histories at once. -/
theorem exists_universallyMeasurable_holding_of_upperExpectation_le
    (h𝒟 : IsMeasurableAnalytic 𝒟) (hY : Measurable Y) (hf : Measurable f) (hc : Measurable c)
    {M : ℝ} (hM : ∀ p, ‖Y p‖ ≤ M)
    (hne : ∀ a, ({P | (a, P) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {P | (a, P) ∈ 𝒟})
    (hNA : ∀ a, NoArbitrage {P | (a, P) ∈ 𝒟} (fun ω ↦ Y (a, ω)))
    (hvalue : ∀ a,
      upperExpectation (localPricingGraph 𝒟 Y) (fun p ↦ (f p : EReal)) a ≤ (c a : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → F, Measurable[universalCompletion X] H ∧
      ∀ a P, (a, P) ∈ 𝒟 →
        ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (H a) (Y (a, ω)) :=
  exists_universallyMeasurable_holding h𝒟 hY hf hc hM (fun a ↦
    (superhedges_section_iff_upperExpectation_le hY hf a (hne a) (hdir a) (hNA a)).2
      (hvalue a)) hε

end MathFinLib.Nondominated

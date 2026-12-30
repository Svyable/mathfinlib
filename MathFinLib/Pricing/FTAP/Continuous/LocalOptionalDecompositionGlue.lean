/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.DoleansMeasure
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralClosed

/-!
# Stitching stopped optional decompositions

Use each new stopped integral only after the previous stop. Its withdrawals between those times
are nonnegative, so the existing cushion suffices at the join even when the decompositions differ.

## Main results

* `exists_vectorIntegral_majorant_of_stoppedDecompositions`: one integral majorizes the process
  less its initial value on the entire horizon.

## References

* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Lemma 3.1.

## Tags

optional decomposition, stochastic integral, localization, consumption, MSC 60G44, MSC 91G10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {V : ℝ≥0 → Ω → ℝ}

/-- Stopped optional decompositions along increasing stops that eventually reach `T` almost surely
supply a single canonical integral dominating `V - V₀` on `[0, T]`. The stopped decompositions need
not agree on their overlapping intervals. -/
theorem exists_vectorIntegral_majorant_of_stoppedDecompositions
    [IsProbabilityMeasure P] [𝓕.IsComplete P] {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ n, IsStoppingTime 𝓕 (τ n)) (hbound : ∀ n ω, τ n ω ≤ T)
    (hmono : ∀ ω, Monotone (τ · ω)) (hevent : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T)
    (hdec : ∀ n, ∃ H G C, IsVectorIntegral 𝓕 P S H G ∧ IsCadlagIncreasing 𝓕 C ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess V (τ n) t ω =
        V 0 ω + stoppedProcess G (τ n) t ω - C t ω) :
    ∃ H G, IsVectorIntegral 𝓕 P S H G ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω ≤ V 0 ω + G t ω := by
  choose H G C hG hC hdec using hdec
  let B (n : ℕ) := stoppedProcess (G n) (τ n)
  let Y : ℕ → ℝ≥0 → Ω → ℝ := Nat.rec (B 0) fun n prev ↦
    prev + (B (n + 1) - stoppedProcess (B (n + 1)) (τ n))
  have hYsucc (n : ℕ) : Y (n + 1) = Y n + (B (n + 1) - stoppedProcess (B (n + 1)) (τ n)) :=
    rfl
  have hY (n : ℕ) : ∃ K, IsVectorIntegral 𝓕 P S K (Y n) := by
    induction n with
    | zero => exact ⟨_, (hG 0).stoppedProcess (hτ 0)⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      have hb := (hG (n + 1)).stoppedProcess (hτ (n + 1))
      have hd := hb.add_smul (hb.stoppedProcess (hτ n)) (-1)
      have hlin : Y (n + 1) = Y n + (1 : ℝ) •
          (B (n + 1) + (-1 : ℝ) • stoppedProcess (B (n + 1)) (τ n)) := by
        simp only [hYsucc n, one_smul, neg_smul, ← sub_eq_add_neg]
      rw [hlin]
      exact ⟨_, hK.add_smul hd 1⟩
  -- Write the stopped processes as evaluation at a minimum of two finite times.
  let a (n : ℕ) (ω : Ω) : ℝ≥0 := (τ n ω).untopA
  have ha (n : ℕ) (ω : Ω) : (a n ω : WithTop ℝ≥0) = τ n ω := by
    dsimp only [a]
    cases ht : τ n ω with
    | top => exact absurd (ht ▸ hbound n ω) (not_le_of_gt (WithTop.coe_lt_top T))
    | coe _ => rfl
  have haT (n : ℕ) (ω : Ω) : a n ω ≤ T := WithTop.coe_le_coe.1 ((ha n ω).trans_le (hbound n ω))
  have ham (ω : Ω) : Monotone (a · ω) := fun m n h ↦
    WithTop.coe_le_coe.1 (by rw [ha, ha]; exact hmono ω h)
  have hstop (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      stoppedProcess X (τ n) t ω = X (min t (a n ω)) ω := by
    rw [stoppedProcess, ← ha n ω, ← WithTop.coe_min]
    rfl
  have hstep (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      Y (n + 1) t ω = Y n t ω +
        (G (n + 1) (min t (a (n + 1) ω)) ω - G (n + 1) (min t (a n ω)) ω) := by
    simp only [hYsucc n, Pi.add_apply, Pi.sub_apply, B, hstop, min_assoc,
      min_eq_left (ham ω (Nat.le_succ n))]
  have hfreeze (n : ℕ) (ω : Ω) (t : ℝ≥0) (ht : a n ω ≤ t) :
      Y n t ω = Y n (a n ω) ω := by
    induction n generalizing t with
    | zero =>
      change B 0 t ω = B 0 (a 0 ω) ω
      simp only [B, hstop, min_eq_right ht, min_self]
    | succ n ih =>
      have hle := ham ω (Nat.le_succ n)
      rw [hstep, hstep, min_eq_right ht, min_self, min_eq_right (hle.trans ht), min_eq_right hle,
        ih t (hle.trans ht), ih (a (n + 1) ω) hle]
  -- At each join, subtract the two local decompositions to keep only the new withdrawals.
  have hmajor : ∀ᵐ ω ∂P, ∀ n t, t ≤ T → stoppedProcess V (τ n) t ω ≤ V 0 ω + Y n t ω := by
    filter_upwards [ae_all_iff.2 hdec] with ω hω n
    induction n with
    | zero =>
      intro t ht
      have h0 : 0 ≤ C 0 t ω :=
        (hC 0).zero ω ▸ (hC 0).mono ω (zero_le (a := t))
      rw [hω 0 t ht]
      exact sub_le_self _ h0
    | succ n ih =>
      intro t ht
      have hle := ham ω (Nat.le_succ n)
      rcases le_total t (a n ω) with hbefore | hafter
      · rw [hstep, min_eq_left (hbefore.trans hle), min_eq_left hbefore, sub_self, add_zero,
          hstop, min_eq_left (hbefore.trans hle)]
        simpa only [hstop, min_eq_left hbefore] using ih t ht
      · have hold := ih (a n ω) (haT n ω)
        have hprev := hω (n + 1) (a n ω) (haT n ω)
        have hnow := hω (n + 1) t ht
        simp only [hstop, min_self, min_eq_left hle] at hold hprev hnow
        rw [hstep, hfreeze n ω t hafter, min_eq_right hafter, hstop]
        linarith only [hold, hprev, hnow, (hC (n + 1)).mono ω hafter]
  let E (n : ℕ) : Set Ω := {ω | τ n ω < (T : WithTop ℝ≥0)}
  have hE : Tendsto (P ∘ E) atTop (𝓝 0) := by
    have hnull : P (⋂ n, E n) = 0 := measure_eq_zero_iff_ae_notMem.2 (hevent.mono fun ω hω ↦ by
      obtain ⟨n, hn⟩ := hω.exists
      exact fun h ↦ (mem_iInter.1 h n : τ n ω < T).ne hn)
    simpa only [hnull] using tendsto_measure_iInter_atTop (μ := P) (s := E)
      (fun n ↦ ((𝓕.le T) _ ((hτ n).measurableSet_lt T)).nullMeasurableSet)
      (fun _ _ h ω hω ↦ (hmono ω h).trans_lt hω) ⟨0, measure_ne_top _ _⟩
  obtain ⟨K, Z, hZ, hlim⟩ := exists_isVectorIntegral_tendstoEmery_of_cauchy hY fun U ε hε ↦ by
    obtain ⟨N, hN⟩ := (hE.eventually (ge_mem_nhds hε)).exists
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    -- Once the horizon is reached, all later increments vanish, even beyond the horizon.
    have hstable (ω : Ω) (hω : τ N ω = T) (t : ℝ≥0) (k : ℕ) (hk : N ≤ k) :
        Y k t ω = Y N t ω := by
      have hhit (j : ℕ) (hj : N ≤ j) : a j ω = T := le_antisymm (haT j ω)
        (WithTop.coe_le_coe.1 (by rw [ha, ← hω]; exact hmono ω hj))
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [hstep, hhit k hk, hhit (k + 1) (hk.trans (Nat.le_succ k)), sub_self, add_zero, ih]
    classical
    let ρ (ω : Ω) : WithTop ℝ≥0 := if ω ∈ E N then 0 else ⊤
    have hρ : {ω | ρ ω ≤ (U : WithTop ℝ≥0)} = E N := by
      ext ω
      change (if ω ∈ E N then 0 else ⊤) ≤ (U : WithTop ℝ≥0) ↔ ω ∈ E N
      by_cases hω : ω ∈ E N
      · rw [ite_eq_left hω]
        exact iff_of_true (WithTop.coe_le_coe.2 zero_le) hω
      · rw [ite_eq_right hω]
        exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top U)) hω
    refine (emerySup_le_add_of_agree (ρ := ρ) (Z := 0) ?_ U ε).trans ?_
    · filter_upwards [(hY m).choose_spec.zero_ae_eq, (hY n).choose_spec.zero_ae_eq]
        with ω hm0 hn0 t ht
      by_cases hω : ω ∈ E N
      · have ht0 : t = 0 := by
          simpa only [ρ, ite_eq_left hω, ← WithTop.coe_zero, WithTop.coe_le_coe, nonpos_iff_eq_zero]
            using ht
        simp only [ht0, Pi.sub_apply, hm0, hn0, sub_self, Pi.zero_apply]
      · have hhit : τ N ω = T := le_antisymm (hbound N ω) (le_of_not_gt hω)
        simp only [Pi.sub_apply, hstable ω hhit t m hm, hstable ω hhit t n hn, sub_self,
          Pi.zero_apply]
    · simpa only [hρ, emerySup_zero 𝓕 P U hε, add_zero, Function.comp_apply] using hN
  obtain ⟨φ, hφ, hφlim⟩ := hlim.tendstoUcp.exists_subseq_ae_tendsto
  refine ⟨K, Z, hZ, ?_⟩
  filter_upwards [hmajor, hevent, hφlim] with ω hmajor hreach hpoint t ht
  refine ge_of_tendsto (tendsto_const_nhds.add (hpoint t)) ?_
  filter_upwards [hφ.eventually hreach] with k hk
  simpa only [stoppedProcess_eq_of_le (u := V) (τ := τ (φ k)) (hk ▸ WithTop.coe_le_coe.2 ht)]
    using hmajor (φ k) t ht

end MathFinLib

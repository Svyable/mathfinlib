/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Jumps.RealizedVarianceOrder

/-!
# MF-OP-040: the solution

The pinned statement of `Catedra/MF_OP_040/Challenge.lean`, repeated and proved by
`MathFinLib.exists_call_realizedVariance_lt_call_quadraticVariation`: the log price is a compensated
Poisson process of rate `1/2` with small jumps of one size, and `f` is a call.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

/-- **MF-OP-040: in a Lévy model with asymmetric jumps the realized variance need not dominate the
quadratic variation in increasing convex order**, whatever the number of periods. -/
theorem MathFinLibFrontier.exists_levy_realized_variance_order_fails (n : ℕ) (hn : n ≠ 0) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (Q : (ℝ≥0 → ℝ) → ℝ) (f : ℝ → ℝ),
      -- a Lévy process
      (∀ ω, X 0 ω = 0) ∧ (∀ ω t, ContinuousWithinAt (fun s ↦ X s ω) (Ici t) t) ∧
      (∀ ω t, ∃ l, Tendsto (fun s ↦ X s ω) (𝓝[<] t) (𝓝 l)) ∧ (∀ t, Measurable[𝓕 t] (X t)) ∧
      (∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P) ∧
      (∀ s h, P.map (fun ω ↦ X (s + h) ω - X s ω) = P.map (X h)) ∧
      -- square-integrable, with a martingale price
      (∀ t, MemLp (X t) 2 P) ∧ Martingale (fun t ω ↦ Real.exp (X t ω)) 𝓕 P ∧
      -- `Q` is the quadratic variation over `[0, n]`
      TendstoInMeasure P (fun (m : ℕ) ω ↦ ∑ k ∈ Finset.range (m + 1),
        (X ((k + 1) * n / (m + 1)) ω - X (k * n / (m + 1)) ω) ^ 2) atTop Q ∧
      -- the order fails
      ConvexOn ℝ univ f ∧ Monotone f ∧
      Integrable (fun ω ↦ f (∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) ^ 2)) P ∧
      Integrable (fun ω ↦ f (Q ω)) P ∧
      ∫ ω, f (∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) ^ 2) ∂P < ∫ ω, f (Q ω) ∂P := by
  obtain ⟨P, N, a, hN, f, -, hmart, hL2, hQ, hconv, hmono, hi, hi', hlt⟩ :=
    MathFinLib.exists_call_realizedVariance_lt_call_quadraticVariation hn
  have := hN.isProbabilityMeasure
  set c : ℝ := ((1 / 2 : ℝ≥0) : ℝ) * (Real.exp a - 1) with hc
  have hinc {s t : ℝ≥0} (hst : s ≤ t) :
      (fun ω ↦ MathFinLib.poissonLogPrice a (1 / 2) N t ω -
        MathFinLib.poissonLogPrice a (1 / 2) N s ω) =
      (fun d : ℕ ↦ a * d - c * (t - s : ℝ≥0)) ∘ fun ω ↦ N t ω - N s ω := by
    ext ω
    simp only [MathFinLib.poissonLogPrice, Function.comp_apply, Nat.cast_sub (hN.mono ω hst),
      NNReal.coe_sub hst, ← hc]
    ring
  have hcast (ω : ℝ≥0 → ℝ) : Monotone fun s ↦ (N s ω : ℝ) := fun _ _ h ↦
    Nat.cast_le.2 (hN.mono ω h)
  refine ⟨P, this, hN.filtration, MathFinLib.poissonLogPrice a (1 / 2) N, fun ω ↦ a ^ 2 * N n ω, f,
    fun ω ↦ by simp [MathFinLib.poissonLogPrice, hN.zero], fun ω t ↦ ?_, fun ω t ↦ ?_, fun t ↦ ?_,
    fun s t hst ↦ ?_, fun s h ↦ ?_, hL2, hmart, hQ, hconv, hmono, hi, hi', hlt⟩
  · exact ((continuous_of_discreteTopology (f := (Nat.cast : ℕ → ℝ))).continuousAt
      |>.comp_continuousWithinAt (hN.rightCont ω t)).const_mul a |>.sub (by fun_prop)
  · exact ⟨_, (((hcast ω).tendsto_leftLim t).const_mul a).sub
      ((by fun_prop : Continuous fun s : ℝ≥0 ↦ c * s).tendsto t |>.mono_left nhdsWithin_le_nhds)⟩
  · exact ((measurable_from_nat (f := fun d ↦ (d : ℝ))).comp
      (hN.measurable_filtration le_rfl)).const_mul a |>.sub_const _
  · rw [hinc hst, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hN.indep_increment hst)
      (MeasurableSpace.comap_mono measurable_from_nat.comap_le)
  · have h0 : MathFinLib.poissonLogPrice a (1 / 2) N h = fun ω ↦
        MathFinLib.poissonLogPrice a (1 / 2) N h ω -
          MathFinLib.poissonLogPrice a (1 / 2) N 0 ω := by
      ext ω
      simp [MathFinLib.poissonLogPrice, hN.zero]
    have hmap {s t : ℝ≥0} (hst : s ≤ t) :
        P.map (fun ω ↦ MathFinLib.poissonLogPrice a (1 / 2) N t ω -
          MathFinLib.poissonLogPrice a (1 / 2) N s ω) =
        (poissonMeasure (1 / 2 * (t - s))).map fun d : ℕ ↦ a * d - c * (t - s : ℝ≥0) := by
      have hm : Measurable fun ω ↦ N t ω - N s ω := (hN.measurable t).sub (hN.measurable s)
      rw [hinc hst, ← Measure.map_map measurable_from_nat hm, hN.map_increment hst]
    rw [h0, hmap le_self_add, hmap zero_le, add_tsub_cancel_left, tsub_zero]

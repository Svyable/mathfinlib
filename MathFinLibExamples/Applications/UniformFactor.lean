/-
Copyright (c) 2026 Graham Bertele, Aditya Viswanathan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Graham Bertele, Aditya Viswanathan
-/
module

public import MathFinLib

/-!
# No finite market completes a uniform factor

A risk factor is uniform on `[0, 1]` under the reference law, as in a one-factor credit model
whose factor is quoted in percentiles. By the horizon `T` the trader can tell, for every `n`,
whether the factor lies in `[0, 1 / (n + 1)]`; this holds in particular when the factor itself
is observed at `T`. Any finite number `d` of discounted assets trade at the dates `0, …, T`,
with arbitrary adapted prices.

**The answer** (`uniformFactor_arbitrage_or_incomplete`): such a market either admits an
arbitrage or leaves some claim unreplicable. Uniqueness of the pricing law on the terminal
information would make that information a partition into at most `(d + 1) ^ T` atoms of
positive probability, so no terminal event of positive probability could be less likely than
the least likely atom. The events `[0, 1 / (n + 1)]` have positive probabilities tending to
zero. The second fundamental theorem turns the failure of uniqueness into the dichotomy.

The support bound for observable laws gives the same conclusion when the factor itself is
observed. The argument here only uses the events `[0, 1 / (n + 1)]`, not the factor's law.

The market is illustrative: frictionless trading in finitely many assets at finitely many
dates. Nothing is said about which of the two failures occurs. The example imports the public
library umbrella.

## Main results

* `uniformFactor_not_existsUnique_pricingLaw`: the pricing law on the terminal information
  is not unique.
* `uniformFactor_arbitrage_or_incomplete`: no arbitrage and completeness cannot both hold.

## Tags

second fundamental theorem, incomplete market, atomless factor, MSC 91G20, MSC 60G42, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.UniformFactor

open MeasureTheory Set

/-- The reference law of the factor: uniform on `[0, 1]`. -/
noncomputable def factorLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure factorLaw := by
  constructor
  rw [factorLaw, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private theorem factorLaw_Icc {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    factorLaw.real (Icc 0 a) = a := by
  rw [measureReal_def, factorLaw, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl h1), Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal h0]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {𝓕 : Filtration ℕ (inferInstance : MeasurableSpace ℝ)} {S : ℕ → ℝ → F} {T : ℕ}

/-- **No unique pricing law.** If the terminal information reveals whether the uniform factor
lies in `[0, 1 / (n + 1)]` for every `n`, equivalent martingale measures do not induce a unique
law on it. -/
theorem uniformFactor_not_existsUnique_pricingLaw
    (hobs : ∀ n : ℕ, MeasurableSet[𝓕 T] (Icc (0 : ℝ) (1 / (n + 1)))) :
    ¬ ∃! ν, ∃ Q, IsEMM 𝓕 factorLaw S T Q ∧ Q.trim (𝓕.le T) = ν := by
  intro hu
  obtain ⟨N, -, A, hA, -, hcover, hunion⟩ :=
    exists_partition_of_existsUnique_isEMM (𝓕.le T) le_rfl hu
  -- there is at least one atom, since the atoms cover a probability space
  have hN : Nonempty (Fin N) := by
    by_contra h
    have := not_nonempty_iff.mp h
    rw [ae_iff] at hcover
    simp [iUnion_of_empty] at hcover
  -- the least likely atom
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j ↦ factorLaw (A j)
  -- every terminal event of positive probability is at least as likely as that atom
  have hbig (B : Set ℝ) (hB : MeasurableSet[𝓕 T] B) (hBpos : 0 < factorLaw B) :
      factorLaw (A j₀) ≤ factorLaw B := by
    obtain ⟨s, hs⟩ := hunion B hB
    rw [measure_congr hs] at hBpos ⊢
    obtain ⟨j, hj⟩ : s.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      simp at hBpos
    exact (hj₀ j).trans (measure_mono (subset_biUnion_of_mem (u := A) hj))
  -- a small interval near zero is less likely than every atom
  have hpos₀ : 0 < factorLaw.real (A j₀) :=
    ENNReal.toReal_pos (hA j₀).2.ne' (measure_ne_top _ _)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos₀
  have hn1 : (1 : ℝ) / (n + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left n.cast_nonneg)
  have hmass := factorLaw_Icc (by positivity) hn1
  have hIpos : 0 < factorLaw (Icc (0 : ℝ) (1 / (n + 1))) := by
    rw [pos_iff_ne_zero]
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hmass
    exact (show (0 : ℝ) < 1 / (n + 1) by positivity).ne hmass
  have hle := ENNReal.toReal_mono (measure_ne_top _ _) (hbig _ (hobs n) hIpos)
  rw [← measureReal_def, ← measureReal_def, hmass] at hle
  linarith

/-- **Arbitrage or incompleteness.** With adapted prices, a market whose terminal information
reveals the uniform factor near zero cannot be both free of arbitrage and complete. -/
theorem uniformFactor_arbitrage_or_incomplete [MeasurableSpace F] [BorelSpace F]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hobs : ∀ n : ℕ, MeasurableSet[𝓕 T] (Icc (0 : ℝ) (1 / (n + 1)))) :
    ¬ (NoArbitrage 𝓕 factorLaw S T ∧ IsCompleteMarket 𝓕 factorLaw S T) := fun h ↦
  uniformFactor_not_existsUnique_pricingLaw hobs
    ((noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM hS).1 h)

end MathFinLib.Examples.UniformFactor

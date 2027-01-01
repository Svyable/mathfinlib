/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import MathFinLib

/-!
# API regression for bounded share superhedging

The zero claim is not costless under an imposed strictly positive inventory:
long inventory two with down excess return minus one requires capital two.

## Main definitions

None.

## Main results

* `forced_inventory_zero_claim`: exact cost for the forced position.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI], 1.2

## Tags

share limits, binomial, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLibTest.BinomialShareBounds

/-- Even the zero claim requires capital when two shares are forced. -/
theorem forced_inventory_zero_claim (x : ℝ) :
    (∃ θ : Unit → ℝ, 2 ≤ θ () ∧ θ () ≤ 2 ∧
      MathFinLib.SuperReplicates (fun (_ : Unit) (up : Bool) ↦ if up then 1 else -1)
        (fun _ ↦ 0) x θ) ↔ 2 ≤ x := by
  have h := MathFinLib.superReplicates_binomial_share_bounds_iff
    (a := 1) (b := 1) (U := 0) (D := 0) (L := 2) (H := 2) (x := x)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

end MathFinLibTest.BinomialShareBounds

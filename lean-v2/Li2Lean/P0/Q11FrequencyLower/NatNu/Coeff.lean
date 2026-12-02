/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Defs
public import Li2Lean.P0.Q11NuHiF

/-!
# The signed Fourier coefficient table

One closed decision: every packed entry lies below the oriented original coefficient
enclosure `q11CoeffI` (lower endpoint at even index, negated upper endpoint at odd index).
-/

@[expose] public section
namespace Li2Lean.P0.Q11Data.NatNu

open Li2Lean.P0.CA.Contour

/-- Signed table entry as a rational on `2^40`. -/
def kappaQOf (packed n : ℕ) : ℚ :=
  cond (coefficient packed n).1 (-((coefficient packed n).2 : ℚ)) ((coefficient packed n).2 : ℚ) /
    1099511627776

/-- Entry `n` is below the oriented original coefficient enclosure. -/
def coeffOK (n : ℕ) : Bool :=
  decide (kappaQOf packedCoefficients n ≤
    if n % 2 = 0 then (q11CoeffI n).lo else -(q11CoeffI n).hi)

def coeffCheck : Bool := (List.range 49).all coeffOK

set_option maxHeartbeats 0 in
theorem coeffCheck_ok : coeffCheck = true := by decide +kernel

end Li2Lean.P0.Q11Data.NatNu
end

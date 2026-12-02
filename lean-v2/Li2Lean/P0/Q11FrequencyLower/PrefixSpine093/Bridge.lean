/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Core

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093
open Li2Lean.P0.CA.Frequency

/- The original head guard, separated from its recursive continuation.
   Exact endpoint equality reconnects each carried literal state. -/
def q11Head083 (r : RowI) (ln : ℤ) (ld : ℕ) (vl vh : List ℤ) : Bool :=
  decide (r.1 = ln) && decide (r.2.1 = ld) && decide (0 < ld) &&
    decide (0 < r.2.2.2.1) && decide ((ld : ℤ) ≤ 2 * ln) &&
    decide (10 * r.2.2.1 ≤ 81 * (r.2.2.2.1 : ℤ)) &&
    decide (r.2.2.2.2 ≤
      q11RowLowerVWeightedTight ln ld r.2.2.1 r.2.2.2.1 vl vh)

theorem q11ChainCons083 (r : RowI) (rs : List RowI)
    (ln : ℤ) (ld : ℕ) (vl vh : List ℤ)
    (he : q11EndValsWeighted r.2.2.1 r.2.2.2.1 = vh)
    (hh : q11Head083 r ln ld vl vh = true)
    (ht : q11ChainCheckWeightedTight rs r.2.2.1 r.2.2.2.1 vh = true) :
    q11ChainCheckWeightedTight (r :: rs) ln ld vl = true := by
  change (q11Head083 r ln ld vl
    (q11EndValsWeighted r.2.2.1 r.2.2.2.1) &&
    q11ChainCheckWeightedTight rs r.2.2.1 r.2.2.2.1
      (q11EndValsWeighted r.2.2.1 r.2.2.2.1)) = true
  rw [he]
  rw [hh, ht]
  rfl

end Li2Lean.P0.Q11Data.PrefixSpine093
end

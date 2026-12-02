/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5449 4096 163489 122880 30550623537 5000000000 54219898584073187174916741038)
    (Row.mk 163489 122880 40877 30720 30550623537 5000000000 13555875259782613995445768916)
    (Row.mk 40877 30720 54509 40960 30550623537 5000000000 18075701160466373342817262791)
    (Row.mk 54509 40960 81773 61440 477401907 78125000 27115352955440863941363102687)
    (Row.mk 81773 61440 32713 24576 477401907 78125000 10846861665516165485245339208)
    (Row.mk 32713 24576 213 160 477401907 78125000 70622279598305945123209058) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C07
end

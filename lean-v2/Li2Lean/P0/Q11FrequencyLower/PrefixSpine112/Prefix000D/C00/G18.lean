/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 12121 20480 14549 24576 1057883017 312500000 7360045416529211036702634408)
    (Row.mk 14549 24576 18191 30720 1057883017 312500000 9200985127935763263806030517)
    (Row.mk 18191 30720 24261 40960 1057883017 312500000 12269217966647325109976679251)
    (Row.mk 24261 40960 36401 61440 33880887557 10000000000 18405683623627599463086497595)
    (Row.mk 36401 61440 72821 122880 33880887557 10000000000 36815080553695095632664595641)
    (Row.mk 72821 122880 607 1024 33880887557 10000000000 306823281827283600925084708) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C00
end

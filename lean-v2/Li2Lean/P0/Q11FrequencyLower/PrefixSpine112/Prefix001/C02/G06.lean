/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12843 20480 77077 122880 1798286563 500000000 37645854135406605307945262020)
    (Row.mk 77077 122880 9637 15360 1798286563 500000000 4706194818790254658626750412)
    (Row.mk 9637 15360 5141 8192 1798286563 500000000 2510217528468913596302813455)
    (Row.mk 5141 8192 38567 61440 17996373399 5000000000 18828483632776439916439448056)
    (Row.mk 38567 61440 77153 122880 17996373399 5000000000 37660671565890834880274414373)
    (Row.mk 77153 122880 6431 10240 17996373399 5000000000 3138697985671569540269430040) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C02
end

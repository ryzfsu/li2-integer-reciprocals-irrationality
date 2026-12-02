/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3285 2048 197119 122880 15074147431 2500000000 60578324399155594241644233812)
    (Row.mk 197119 122880 98569 61440 15074147431 2500000000 30290953829186067389873910041)
    (Row.mk 98569 61440 65719 40960 15074147431 2500000000 20195163636139645284033673309)
    (Row.mk 65719 40960 24647 15360 60297542581 10000000000 7573634268662203044927467084)
    (Row.mk 24647 15360 39439 24576 60297542581 10000000000 12118531476201965362684114751)
    (Row.mk 39439 24576 32869 20480 60297542581 10000000000 10099373433926194889489718154) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C01
end

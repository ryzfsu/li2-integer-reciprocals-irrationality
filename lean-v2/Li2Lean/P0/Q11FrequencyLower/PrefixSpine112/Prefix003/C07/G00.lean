/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4517 5120 108427 122880 6058453097 1250000000 43713393525541576214295920043)
    (Row.mk 108427 122880 54223 61440 6058453097 1250000000 21858523719633081063929243140)
    (Row.mk 54223 61440 7231 8192 6058453097 1250000000 2914713421905886791598604711)
    (Row.mk 7231 8192 27121 30720 12121664187 2500000000 10931088798378528282587941426)
    (Row.mk 27121 30720 108503 122880 12121664187 2500000000 43728009034049711489084905491)
    (Row.mk 108503 122880 18087 20480 12121664187 2500000000 7288610475033535076267741973) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C07
end

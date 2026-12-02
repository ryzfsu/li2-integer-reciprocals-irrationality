/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31463 20480 188797 122880 15110238673 2500000000 59007951712651550694917494800)
    (Row.mk 188797 122880 11801 7680 15110238673 2500000000 3688221196893732627577350776)
    (Row.mk 11801 7680 12589 8192 15110238673 2500000000 3934341771868429778284390526)
    (Row.mk 12589 8192 94427 61440 60437136893 10000000000 29509356997916766903454358492)
    (Row.mk 94427 61440 188873 122880 60437136893 10000000000 59022301403722792207209576468)
    (Row.mk 188873 122880 15741 10240 60437136893 10000000000 4918824066808002516540579241) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C07
end

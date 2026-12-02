/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18239 20480 109453 122880 12202084777 2500000000 43910670097854909832694884058)
    (Row.mk 109453 122880 3421 3840 12202084777 2500000000 1372322584454698544843894540)
    (Row.mk 3421 3840 36497 40960 12202084777 2500000000 14639325094390247766176446980)
    (Row.mk 36497 40960 10951 12288 48827152309 10000000000 4392162783972208576313252817)
    (Row.mk 10951 12288 109529 122880 48827152309 10000000000 43925280372210385131303543090)
    (Row.mk 109529 122880 9129 10240 48827152309 10000000000 3660744406720136972419791823) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C01
end

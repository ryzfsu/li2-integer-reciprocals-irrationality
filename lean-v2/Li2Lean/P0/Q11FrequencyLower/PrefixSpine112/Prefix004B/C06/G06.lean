/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21051 20480 25265 24576 26928162841 5000000000 9429070304785142531729679227)
    (Row.mk 25265 24576 15793 15360 26928162841 5000000000 5893623112397580496537065115)
    (Row.mk 15793 15360 42121 40960 26928162841 5000000000 15717539418327790798496498672)
    (Row.mk 42121 40960 63191 61440 53871620267 10000000000 23578125795669197131807110432)
    (Row.mk 63191 61440 126401 122880 53871620267 10000000000 47159884908250204502350802574)
    (Row.mk 126401 122880 2107 2048 53871620267 10000000000 786058636762054943803901440) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C06
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 31349 20480 188113 122880 30245899569 5000000000 58878797334334669472053325076)
    (Row.mk 188113 122880 47033 30720 30245899569 5000000000 14720596282590905640340607408)
    (Row.mk 47033 30720 62717 40960 30245899569 5000000000 19628657638801899941180932929)
    (Row.mk 62717 40960 18817 12288 2419487449 400000000 5888956069246272657907272494)
    (Row.mk 18817 12288 188189 122880 2419487449 400000000 58893148458536527698556359237)
    (Row.mk 188189 122880 3921 2560 2419487449 400000000 1227015337804769325059663094) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C05
end

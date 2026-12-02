/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 10259 20480 61573 122880 27535036667 10000000000 34609199562354504390283016080)
    (Row.mk 61573 122880 7699 15360 27535036667 10000000000 4326617421541972131419539512)
    (Row.mk 7699 15360 20537 40960 27535036667 10000000000 11538893044383475219144223086)
    (Row.mk 20537 40960 6163 12288 13789330863 5000000000 3462041884481438341384275173)
    (Row.mk 6163 12288 61649 122880 13789330863 5000000000 34624158507343576432854950027)
    (Row.mk 61649 122880 5139 10240 13789330863 5000000000 2885658176729493644810960727) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C00
end

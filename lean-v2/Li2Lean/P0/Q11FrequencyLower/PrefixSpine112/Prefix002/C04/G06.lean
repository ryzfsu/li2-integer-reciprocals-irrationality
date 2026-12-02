/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15427 20480 92581 122880 21343438633 5000000000 40656893396371251784564848005)
    (Row.mk 92581 122880 2315 3072 21343438633 5000000000 1016514250360458713323622582)
    (Row.mk 2315 3072 30873 40960 21343438633 5000000000 13554748867378643913624904082)
    (Row.mk 30873 40960 46319 61440 21354751169 5000000000 20333961579766113618298385133)
    (Row.mk 46319 61440 92657 122880 21354751169 5000000000 40671599686615457806192458250)
    (Row.mk 92657 122880 7723 10240 21354751169 5000000000 3389606348616153599584850445) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C04
end

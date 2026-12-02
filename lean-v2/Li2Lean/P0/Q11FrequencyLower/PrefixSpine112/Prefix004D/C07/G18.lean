/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22381 20480 26861 24576 5588161207 1000000000 9733942182499083206403261642)
    (Row.mk 26861 24576 33581 30720 5588161207 1000000000 12168334124216145593141208467)
    (Row.mk 33581 30720 44781 40960 5588161207 1000000000 16225654021184172835932492723)
    (Row.mk 44781 40960 67181 61440 1746725951 312500000 24340293806281587476830924754)
    (Row.mk 67181 61440 134381 122880 1746725951 312500000 48684213143900501030055516274)
    (Row.mk 134381 122880 35 32 1746725951 312500000 12679124650408449182626475) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C07
end

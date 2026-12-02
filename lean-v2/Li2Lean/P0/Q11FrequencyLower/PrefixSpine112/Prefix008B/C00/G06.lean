/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 30323 20480 181957 122880 61635158069 10000000000 57715814953932025248226866879)
    (Row.mk 181957 122880 22747 15360 61635158069 10000000000 7214925760556616711339536875)
    (Row.mk 22747 15360 12133 8192 61635158069 10000000000 3848199813624736630130689000)
    (Row.mk 12133 8192 91007 61440 1925885659 312500000 28863294156844175651488776454)
    (Row.mk 91007 61440 182033 122880 1925885659 312500000 57730179412406817516587718506)
    (Row.mk 182033 122880 15171 10240 1925885659 312500000 4811147541710702155630865017) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C00
end

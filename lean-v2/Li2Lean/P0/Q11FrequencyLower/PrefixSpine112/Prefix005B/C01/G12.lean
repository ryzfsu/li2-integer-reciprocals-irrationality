/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11561 10240 138751 122880 28453496999 5000000000 49517623832191078845873163009)
    (Row.mk 138751 122880 13877 12288 28453496999 5000000000 4952124538438068153195150310)
    (Row.mk 13877 12288 46263 40960 28453496999 5000000000 16508288973260604244693083586)
    (Row.mk 46263 40960 17351 15360 14229912661 2500000000 6191061054799769397986991614)
    (Row.mk 17351 15360 138827 122880 14229912661 2500000000 49532109940233390518929885351)
    (Row.mk 138827 122880 23141 20480 14229912661 2500000000 8255955237548533213835112382) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C01
end

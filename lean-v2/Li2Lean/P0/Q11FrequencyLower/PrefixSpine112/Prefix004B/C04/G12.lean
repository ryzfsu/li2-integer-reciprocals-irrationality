/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10459 10240 125527 122880 26820479621 5000000000 46992732138119109618796561321)
    (Row.mk 125527 122880 62773 61440 26820479621 5000000000 23498183167222753691589670183)
    (Row.mk 62773 61440 8371 8192 26820479621 5000000000 3133333367408638381859543553)
    (Row.mk 8371 8192 7849 7680 1676763107 312500000 2937727166760991919169063343)
    (Row.mk 7849 7680 125603 122880 1676763107 312500000 47007268805588946939842681630)
    (Row.mk 125603 122880 20937 20480 1676763107 312500000 7835150487228892935761297508) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C04
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 883 512 211939 122880 60981229697 10000000000 63370603222831874888195779456)
    (Row.mk 211939 122880 105979 61440 60981229697 10000000000 31687089897486497704423104222)
    (Row.mk 105979 61440 70659 40960 60981229697 10000000000 21125918786367938679991635387)
    (Row.mk 70659 40960 52999 30720 60985055827 10000000000 15845333228806423207095888282)
    (Row.mk 52999 30720 42403 24576 60985055827 10000000000 12676981892667996302354495525)
    (Row.mk 42403 24576 35339 20480 60985055827 10000000000 10564747667241339586471595047) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C02
end

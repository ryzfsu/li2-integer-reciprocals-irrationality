/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31539 20480 189253 122880 15103014971 2500000000 59094047481545495813668723582)
    (Row.mk 189253 122880 23659 15360 15103014971 2500000000 7387204335197173733356065870)
    (Row.mk 23659 15360 63097 40960 15103014971 2500000000 19700407290577045271165104084)
    (Row.mk 63097 40960 18931 12288 30204351949 5000000000 5910480905200853222784660823)
    (Row.mk 18931 12288 189329 122880 30204351949 5000000000 59108396222411377242579959508)
    (Row.mk 189329 122880 15779 10240 30204351949 5000000000 4925998615245122379079159147) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C00
end

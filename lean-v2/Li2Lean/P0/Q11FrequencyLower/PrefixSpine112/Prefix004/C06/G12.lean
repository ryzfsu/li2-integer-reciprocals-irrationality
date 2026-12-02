/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10231 10240 122791 122880 52884980881 10000000000 46469200459271296454798312193)
    (Row.mk 122791 122880 12281 12288 52884980881 10000000000 4647283753239754240055582567)
    (Row.mk 12281 12288 40943 40960 52884980881 10000000000 15492158195070041513465072973)
    (Row.mk 40943 40960 3839 3840 26450505903 5000000000 1452503488053556608938122921)
    (Row.mk 3839 3840 122867 122880 26450505903 5000000000 46483748629913370330066370932)
    (Row.mk 122867 122880 20481 20480 26450505903 5000000000 7747897603635594441119825415) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C06
end

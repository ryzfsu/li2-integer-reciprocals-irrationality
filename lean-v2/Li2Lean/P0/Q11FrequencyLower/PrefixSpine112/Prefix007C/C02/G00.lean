/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3579 2560 171811 122880 61776778491 10000000000 55796584430833141119922521303)
    (Row.mk 171811 122880 17183 12288 61776778491 10000000000 5580018151918459373999724500)
    (Row.mk 17183 12288 57283 40960 61776778491 10000000000 18601259531933719032580130761)
    (Row.mk 57283 40960 42967 30720 61779591131 10000000000 13951843915171275079430453168)
    (Row.mk 42967 30720 171887 122880 61779591131 10000000000 55810972713838691932123013408)
    (Row.mk 171887 122880 28651 20480 61779591131 10000000000 9302428292544033313488802499) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C02
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4377 2560 42023 24576 1901948341 312500000 12605442958781683516040916542)
    (Row.mk 42023 24576 105067 61440 1901948341 312500000 31515396070699715769538868439)
    (Row.mk 105067 61440 70051 40960 1901948341 312500000 21011456493582837432817034526)
    (Row.mk 70051 40960 52543 30720 760824423 125000000 15759486702989261499400495987)
    (Row.mk 52543 30720 210191 122880 760824423 125000000 63041524135026418458024352214)
    (Row.mk 210191 122880 7007 4096 760824423 125000000 2101503381665267172784026796) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C06
end

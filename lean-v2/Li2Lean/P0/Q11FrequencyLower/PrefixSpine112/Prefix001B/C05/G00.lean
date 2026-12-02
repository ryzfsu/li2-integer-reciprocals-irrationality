/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 683 1024 81979 122880 7644291201 2000000000 38600357710358311230451040477)
    (Row.mk 81979 122880 40999 61440 7644291201 2000000000 19302026315009345424813697188)
    (Row.mk 40999 61440 27339 40960 7644291201 2000000000 12869249171413202397722044175)
    (Row.mk 27339 40960 20509 30720 7649383563 2000000000 9652860590757808573854703641)
    (Row.mk 20509 30720 16411 24576 7649383563 2000000000 7723027435280748439846474432)
    (Row.mk 16411 24576 13679 20480 7649383563 2000000000 6436471992394549492991971421) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C05
end

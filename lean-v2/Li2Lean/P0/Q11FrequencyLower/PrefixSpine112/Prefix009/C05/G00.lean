/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8127 5120 195067 122880 1506890773 250000000 60191278077219420453992360044)
    (Row.mk 195067 122880 97543 61440 1506890773 250000000 30097431168214212052510936300)
    (Row.mk 97543 61440 13007 8192 1506890773 250000000 4013229772419311183319855440)
    (Row.mk 13007 8192 48781 30720 235452489 39062500 15050507706701205250451405785)
    (Row.mk 48781 30720 195143 122880 235452489 39062500 60205615057975553072586983965)
    (Row.mk 195143 122880 32527 20480 235452489 39062500 10034866546633922128643705081) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C05
end

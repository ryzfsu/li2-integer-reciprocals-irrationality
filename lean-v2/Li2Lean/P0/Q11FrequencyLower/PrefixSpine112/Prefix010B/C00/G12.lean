/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17603 10240 42251 24576 60935829201 10000000000 12648368255885343272572376924)
    (Row.mk 42251 24576 105637 61440 60935829201 10000000000 31622709070422187494488071640)
    (Row.mk 105637 61440 70431 40960 60935829201 10000000000 21082998331400903142189272913)
    (Row.mk 70431 40960 13207 7680 1904361747 312500000 3953285739968942931847922193)
    (Row.mk 13207 7680 211331 122880 1904361747 312500000 63256148676746874359579781444)
    (Row.mk 211331 122880 7045 4096 1904361747 312500000 2108657516864514612866025001) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C00
end

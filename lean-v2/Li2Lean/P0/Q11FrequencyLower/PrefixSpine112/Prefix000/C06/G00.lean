/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1337 2560 12839 24576 7305491851 2500000000 7024967058917102281120702945)
    (Row.mk 12839 24576 32107 61440 7305491851 2500000000 17564284233603600654813123866)
    (Row.mk 32107 61440 21411 40960 7305491851 2500000000 11710767197598565549047628142)
    (Row.mk 21411 40960 16063 30720 29255918177 10000000000 8784008667841497233826397284)
    (Row.mk 16063 30720 64271 122880 29255918177 10000000000 35139767702933063131986116511)
    (Row.mk 64271 122880 2143 4096 29255918177 10000000000 1171450022917063254648667425) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C06
end

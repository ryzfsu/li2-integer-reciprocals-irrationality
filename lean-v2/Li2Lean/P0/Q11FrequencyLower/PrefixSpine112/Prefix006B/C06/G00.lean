/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3237 2560 31079 24576 15010025823 2500000000 10536811108024959088849741874)
    (Row.mk 31079 24576 77707 61440 15010025823 2500000000 26343831842081830689912767650)
    (Row.mk 77707 61440 51811 40960 15010025823 2500000000 17563757271420882735021668599)
    (Row.mk 51811 40960 38863 30720 60048747059 10000000000 13173719982606154849789671251)
    (Row.mk 38863 30720 155471 122880 60048747059 10000000000 52698488032652437646021748580)
    (Row.mk 155471 122880 5183 4096 60048747059 10000000000 1756736537364965494485759540) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C06
end

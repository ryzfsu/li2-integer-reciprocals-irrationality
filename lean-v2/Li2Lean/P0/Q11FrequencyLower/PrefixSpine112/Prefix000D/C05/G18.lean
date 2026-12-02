/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 12501 20480 15005 24576 8744968439 2500000000 7449109999266651591080098482)
    (Row.mk 15005 24576 18761 30720 8744968439 2500000000 9312314651153441437362155027)
    (Row.mk 18761 30720 25021 40960 8744968439 2500000000 12417655724481850640425188431)
    (Row.mk 25021 40960 37541 61440 35007617371 10000000000 18628337851420198386535821202)
    (Row.mk 37541 61440 75101 122880 35007617371 10000000000 37260384192810075791802148278)
    (Row.mk 75101 122880 313 512 35007617371 10000000000 155267052680693165215533437) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C05
end

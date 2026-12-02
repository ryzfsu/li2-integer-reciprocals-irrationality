/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8749 10240 105007 122880 47303271423 10000000000 43055285397585069855186653715)
    (Row.mk 105007 122880 52513 61440 47303271423 10000000000 21529471902754892885485101569)
    (Row.mk 52513 61440 7003 8192 47303271423 10000000000 2870840145859732158546548085)
    (Row.mk 7003 8192 13133 15360 946460827 200000000 5383282568093770999616951882)
    (Row.mk 13133 15360 105083 122880 946460827 200000000 43069918876078848690567572650)
    (Row.mk 105083 122880 17517 20480 946460827 200000000 7178929530314754711132742252) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C07
end

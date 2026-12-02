/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3891 4096 116749 122880 51118816029 10000000000 45311554399246337499993434407)
    (Row.mk 116749 122880 3649 3840 51118816029 10000000000 1416099943202523411141105534)
    (Row.mk 3649 3840 38929 40960 51118816029 10000000000 15106280647934855112183412260)
    (Row.mk 38929 40960 58403 61440 5113609807 1000000000 22661242841611535317106708584)
    (Row.mk 58403 61440 23365 24576 5113609807 1000000000 9065225880148309582510981225)
    (Row.mk 23365 24576 9737 10240 5113609807 1000000000 3777481091363773192023378510) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C01
end

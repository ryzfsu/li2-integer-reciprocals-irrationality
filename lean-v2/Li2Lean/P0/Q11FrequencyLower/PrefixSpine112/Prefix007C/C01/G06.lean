/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5715 4096 171469 122880 61759305667 10000000000 55731834831250577485697224677)
    (Row.mk 171469 122880 5359 3840 61759305667 10000000000 1741732254100585425780077844)
    (Row.mk 5359 3840 57169 40960 61759305667 10000000000 18579676473137018245904873496)
    (Row.mk 57169 40960 85763 61440 12352457671 2000000000 27871313347914910322530181117)
    (Row.mk 85763 61440 34309 24576 12352457671 2000000000 11149244792095462114436573626)
    (Row.mk 34309 24576 14297 10240 12352457671 2000000000 4645818434446316929044897209) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C01
end

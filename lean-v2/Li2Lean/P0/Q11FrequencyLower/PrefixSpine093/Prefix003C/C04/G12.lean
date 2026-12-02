/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9547 10240 114583 122880 25226655259 5000000000 44896018134175747050701326135)
    (Row.mk 114583 122880 57301 61440 25226655259 5000000000 22449832225151362727016365754)
    (Row.mk 57301 61440 38207 40960 25226655259 5000000000 14967770247968377316418584676)
    (Row.mk 38207 40960 1433 1536 12617760899 2500000000 561336962687355666180097224)
    (Row.mk 1433 1536 114659 122880 12617760899 2500000000 44910603263558174431776732000)
    (Row.mk 114659 122880 19113 20480 12617760899 2500000000 7485708248269963081444270975) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C04
end

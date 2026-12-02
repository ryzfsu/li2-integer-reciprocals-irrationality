/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18847 20480 113101 122880 49988067943 10000000000 44611535624231397404639889040)
    (Row.mk 113101 122880 707 768 49988067943 10000000000 278844898214563443281657447)
    (Row.mk 707 768 37713 40960 49988067943 10000000000 14872943927156902537373326526)
    (Row.mk 37713 40960 56579 61440 2000244443 400000000 22311239912829349120251781244)
    (Row.mk 56579 61440 113177 122880 2000244443 400000000 44626127846899751708302084428)
    (Row.mk 113177 122880 9433 10240 2000244443 400000000 3719147987099957919815370194) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C01
end

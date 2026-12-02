/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15703 10240 37691 24576 60465176969 10000000000 11788675227270381924775223310)
    (Row.mk 37691 24576 94237 61440 60465176969 10000000000 29473481876448002594526300126)
    (Row.mk 94237 61440 62831 40960 60465176969 10000000000 19650183786495337326379922929)
    (Row.mk 62831 40960 5891 3840 30230489449 5000000000 1842316842378867101196130270)
    (Row.mk 5891 3840 188531 122880 30230489449 5000000000 58957726542811027763240234364)
    (Row.mk 188531 122880 6285 4096 30230489449 5000000000 1965377137318322330119648554) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C06
end

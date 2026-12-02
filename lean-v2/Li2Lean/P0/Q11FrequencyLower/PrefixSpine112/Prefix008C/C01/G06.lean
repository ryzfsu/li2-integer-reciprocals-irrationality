/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31007 20480 186061 122880 15179749033 2500000000 58491256183802721343513423623)
    (Row.mk 186061 122880 1163 768 15179749033 2500000000 365592781682850239099269373)
    (Row.mk 1163 768 62033 40960 15179749033 2500000000 19499477981507555403366221290)
    (Row.mk 62033 40960 93059 61440 485684787 80000000 29251011404802239974668978810)
    (Row.mk 93059 61440 186137 122880 485684787 80000000 58505611664503353751455411204)
    (Row.mk 186137 122880 15513 10240 485684787 80000000 4875766709101763452427334702) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C01
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 11247 20480 67501 122880 31105471779 10000000000 35773712133249070858483166639)
    (Row.mk 67501 122880 211 384 31105471779 10000000000 111804491694390197846693245)
    (Row.mk 211 384 22513 40960 31105471779 10000000000 11927054168880116460656627839)
    (Row.mk 22513 40960 33779 61440 31136702557 10000000000 17892443813284716302562398703)
    (Row.mk 33779 61440 67577 122880 31136702557 10000000000 35788612702006010559192401076)
    (Row.mk 67577 122880 5633 10240 31136702557 10000000000 2982694811080331239288197079) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C05
end

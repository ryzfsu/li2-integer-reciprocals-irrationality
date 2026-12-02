/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1489 2560 71491 122880 33216296983 10000000000 36555049711849430126523520309)
    (Row.mk 71491 122880 7151 12288 33216296983 10000000000 3655876586784424763899742744)
    (Row.mk 7151 12288 23843 40960 33216296983 10000000000 12187493994037544265999339969)
    (Row.mk 23843 40960 17887 30720 33245462619 10000000000 9141549513666826801064146800)
    (Row.mk 17887 30720 71567 122880 33245462619 10000000000 36569914085520987144881659171)
    (Row.mk 71567 122880 11931 20480 33245462619 10000000000 6095605012447730599367246333) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C06
end

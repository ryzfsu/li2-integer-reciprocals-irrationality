/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13299 20480 79813 122880 37241161191 10000000000 38178901954735949006417553905)
    (Row.mk 79813 122880 9979 15360 37241161191 10000000000 4772825122776586267344694862)
    (Row.mk 9979 15360 26617 40960 37241161191 10000000000 12728766657687815623156967047)
    (Row.mk 26617 40960 7987 12288 7453456537 2000000000 3818999892729886171112686629)
    (Row.mk 7987 12288 79889 122880 7453456537 2000000000 38193697844929572948175805664)
    (Row.mk 79889 122880 6659 10240 7453456537 2000000000 3183116393830517886591525672) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C00
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 19759 20480 118573 122880 1033319469 200000000 45661258426790510440459779372)
    (Row.mk 118573 122880 1853 1920 1033319469 200000000 713514064538446011110421497)
    (Row.mk 1853 1920 39537 40960 1033319469 200000000 15222847270906504244088844681)
    (Row.mk 39537 40960 11863 12288 6460359637 1250000000 4567218347357253615322273222)
    (Row.mk 11863 12288 118649 122880 6460359637 1250000000 45675825113024734959635651549)
    (Row.mk 118649 122880 9889 10240 6460359637 1250000000 3806622227590102289535686676) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C05
end

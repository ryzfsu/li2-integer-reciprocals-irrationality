/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29487 20480 176941 122880 61898670209 10000000000 56767379368514830420696204730)
    (Row.mk 176941 122880 553 384 61898670209 10000000000 177409291778028542443991318)
    (Row.mk 553 384 58993 40960 61898670209 10000000000 18924855786093438899209481606)
    (Row.mk 58993 40960 88499 61440 15474572183 2500000000 28389080668225247902816327088)
    (Row.mk 88499 61440 177017 122880 15474572183 2500000000 56781755303481786402078816751)
    (Row.mk 177017 122880 14753 10240 15474572183 2500000000 4732112438281358620069820493) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C05
end

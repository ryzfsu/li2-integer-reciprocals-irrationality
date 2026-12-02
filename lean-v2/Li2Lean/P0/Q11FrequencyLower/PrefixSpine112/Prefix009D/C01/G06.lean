/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 34047 20480 204301 122880 60537479339 10000000000 61932157221910905720043671641)
    (Row.mk 204301 122880 1277 768 60537479339 10000000000 387098357046933154541352478)
    (Row.mk 1277 768 68113 40960 60537479339 10000000000 20646439008175409862940021759)
    (Row.mk 68113 40960 102179 61440 12108039141 2000000000 30971448456481584083508714018)
    (Row.mk 102179 61440 204377 122880 12108039141 2000000000 61946476792821607974071723261)
    (Row.mk 204377 122880 17033 10240 12108039141 2000000000 5162504722008586347954095120) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C01
end

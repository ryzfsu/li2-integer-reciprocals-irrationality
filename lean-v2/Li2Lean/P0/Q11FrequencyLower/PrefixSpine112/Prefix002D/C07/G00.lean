/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 873 1024 104779 122880 47224067439 10000000000 43011382508111859565927971228)
    (Row.mk 104779 122880 52399 61440 47224067439 10000000000 21507520611503639471983276683)
    (Row.mk 52399 61440 34939 40960 47224067439 10000000000 14339566637428634262683023032)
    (Row.mk 34939 40960 26209 30720 23621943547 5000000000 10755589643988566644087677260)
    (Row.mk 26209 30720 20971 24576 23621943547 5000000000 8605203442803780703672437767)
    (Row.mk 20971 24576 17479 20480 23621943547 5000000000 7171612637747724092648853347) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C07
end

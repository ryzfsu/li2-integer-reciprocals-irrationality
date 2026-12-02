/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 19987 20480 119941 122880 26034201589 5000000000 45923406668101004586962207925)
    (Row.mk 119941 122880 2999 3072 26034201589 5000000000 1148176171079167429857343880)
    (Row.mk 2999 3072 39993 40960 26034201589 5000000000 15310228999061957033637769949)
    (Row.mk 39993 40960 59999 61440 26042511801 5000000000 22967163565081764961135438283)
    (Row.mk 59999 61440 120017 122880 26042511801 5000000000 45937967242104675658948551402)
    (Row.mk 120017 122880 10003 10240 26042511801 5000000000 3828467277751192391443599151) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C00
end

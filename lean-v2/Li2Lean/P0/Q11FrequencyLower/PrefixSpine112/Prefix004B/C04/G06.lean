/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 20899 20480 125413 122880 10722000689 2000000000 46970926547416485437997833951)
    (Row.mk 125413 122880 15679 15360 10722000689 2000000000 5871820107711577149997912952)
    (Row.mk 15679 15360 41817 40960 10722000689 2000000000 15659398385433017694414506909)
    (Row.mk 41817 40960 12547 12288 26812743633 5000000000 4698182943124035775483217527)
    (Row.mk 12547 12288 125489 122880 26812743633 5000000000 46985463686521094444819116654)
    (Row.mk 125489 122880 10459 10240 26812743633 5000000000 3915758160178818745572095956) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C04
end

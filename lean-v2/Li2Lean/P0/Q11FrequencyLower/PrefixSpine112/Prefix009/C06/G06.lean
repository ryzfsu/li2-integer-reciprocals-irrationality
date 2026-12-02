/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32603 20480 195637 122880 30139355181 5000000000 60298801793981560141184065673)
    (Row.mk 195637 122880 24457 15360 30139355181 5000000000 7537798221685302115351092019)
    (Row.mk 24457 15360 13045 8192 30139355181 5000000000 4020397982912361850151435446)
    (Row.mk 13045 8192 97847 61440 2411165603 400000000 30154776852296125118867780706)
    (Row.mk 97847 61440 195713 122880 2411165603 400000000 60313137656204541589067633997)
    (Row.mk 195713 122880 16311 10240 2411165603 400000000 5026393466543663218163261958) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C06
end

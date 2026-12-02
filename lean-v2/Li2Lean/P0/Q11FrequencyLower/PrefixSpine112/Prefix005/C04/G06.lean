/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 22723 20480 136357 122880 7045522443 1250000000 49061172662379871931439220140)
    (Row.mk 136357 122880 17047 15360 7045522443 1250000000 6133099544970064506652925413)
    (Row.mk 17047 15360 9093 8192 7045522443 1250000000 3271228002658651174490250149)
    (Row.mk 9093 8192 68207 61440 28188678691 5000000000 24536021851370725289499173098)
    (Row.mk 68207 61440 136433 122880 28188678691 5000000000 49075667348349387745699498455)
    (Row.mk 136433 122880 11371 10240 28188678691 5000000000 4089940914725616731484238261) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C04
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1001 1280 19223 24576 22031790697 5000000000 8268046213937443222681067725)
    (Row.mk 19223 24576 48067 61440 22031790697 5000000000 20671951092413932577432351193)
    (Row.mk 48067 61440 32051 40960 22031790697 5000000000 13782524423706046919330463578)
    (Row.mk 32051 40960 24043 30720 44085358379 10000000000 10337811082141431692425288047)
    (Row.mk 24043 30720 96191 122880 44085358379 10000000000 41354915357178304248183937573)
    (Row.mk 96191 122880 3207 4096 44085358379 10000000000 1378619545232118382139837299) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C04
end

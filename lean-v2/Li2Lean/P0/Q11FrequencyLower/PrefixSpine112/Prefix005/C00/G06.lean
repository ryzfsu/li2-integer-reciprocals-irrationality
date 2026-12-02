/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 22419 20480 134533 122880 6992001563 1250000000 48713216758832740395304841987)
    (Row.mk 134533 122880 16819 15360 6992001563 1250000000 6089605266410951927619566518)
    (Row.mk 16819 15360 44857 40960 6992001563 1250000000 16240155828702862531459784358)
    (Row.mk 44857 40960 13459 12288 1748424443 312500000 4872409282329959310921059184)
    (Row.mk 13459 12288 134609 122880 1748424443 312500000 48727718142864566968539220780)
    (Row.mk 134609 122880 11219 10240 1748424443 312500000 4060945287067286915446915194) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C00
end

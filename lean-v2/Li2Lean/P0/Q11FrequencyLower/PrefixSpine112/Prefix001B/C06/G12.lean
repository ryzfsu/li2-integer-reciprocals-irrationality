/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6887 10240 82663 122880 19262944479 5000000000 38733352563678352177733804262)
    (Row.mk 82663 122880 41341 61440 19262944479 5000000000 19368523106949656840091423115)
    (Row.mk 41341 61440 27567 40960 19262944479 5000000000 12913579943014858907655425923)
    (Row.mk 27567 40960 517 768 7710229953 2000000000 242152708807026080620277054)
    (Row.mk 517 768 82739 122880 7710229953 2000000000 38748126954148129882001230857)
    (Row.mk 82739 122880 13793 20480 7710229953 2000000000 6458636744021078571000695918) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C06
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13527 20480 81181 122880 4732900693 1250000000 38445138947444645617839143062)
    (Row.mk 81181 122880 1015 1536 4732900693 1250000000 480610442060034992663916462)
    (Row.mk 1015 1536 27073 40960 4732900693 1250000000 12817510582096849817535210191)
    (Row.mk 27073 40960 40619 61440 37888906111 10000000000 19228114045959119619379356064)
    (Row.mk 40619 61440 81257 122880 37888906111 10000000000 38459924401696208197272547793)
    (Row.mk 81257 122880 6773 10240 37888906111 10000000000 3205301722969565973263311139) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C03
end

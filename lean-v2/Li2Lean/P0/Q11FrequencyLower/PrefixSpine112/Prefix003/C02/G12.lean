/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8863 10240 21275 24576 47774329799 10000000000 8663725175511537353761577282)
    (Row.mk 21275 24576 53197 61440 47774329799 10000000000 21661141231605354147328642048)
    (Row.mk 53197 61440 35471 40960 47774329799 10000000000 14441979674596033463076768919)
    (Row.mk 35471 40960 1663 1920 47793802789 10000000000 677024930614003303249632686)
    (Row.mk 1663 1920 106451 122880 47793802789 10000000000 43333252069741387520087276181)
    (Row.mk 106451 122880 3549 4096 47793802789 10000000000 1444563618504332423648500837) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C02
end

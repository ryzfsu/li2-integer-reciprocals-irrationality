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

theorem g00 : chainSix packedCoefficients
    (Row.mk 2211 2560 106147 122880 9539262913 2000000000 43274744891508542997707958390)
    (Row.mk 106147 122880 53083 61440 9539262913 2000000000 21639200889282543266605101823)
    (Row.mk 53083 61440 7079 8192 9539262913 2000000000 2885470576031309966274682771)
    (Row.mk 7079 8192 26551 30720 23857918441 5000000000 10821428869307151636494146596)
    (Row.mk 26551 30720 106223 122880 23857918441 5000000000 43289372288848330156511104708)
    (Row.mk 106223 122880 17707 20480 23857918441 5000000000 7215504845889198432769039229) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C02
end

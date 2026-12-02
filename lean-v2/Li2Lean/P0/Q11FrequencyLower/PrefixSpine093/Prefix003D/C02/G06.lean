/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 19531 20480 23441 24576 51256740831 10000000000 9079799832045104108401100370)
    (Row.mk 23441 24576 14653 15360 51256740831 10000000000 5675330302382586588864397234)
    (Row.mk 14653 15360 39081 40960 51256740831 10000000000 15135428552037207781336865860)
    (Row.mk 39081 40960 58631 61440 25636964081 5000000000 22704964435691777844083603575)
    (Row.mk 58631 61440 117281 122880 25636964081 5000000000 45413572064881731276404714544)
    (Row.mk 117281 122880 1955 2048 25636964081 5000000000 756953587276856498809993663) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C02
end

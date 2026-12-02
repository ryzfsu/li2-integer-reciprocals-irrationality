/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13803 10240 33131 24576 61322797533 10000000000 10926099339498528765226556748)
    (Row.mk 33131 24576 82837 61440 61322797533 10000000000 27317048855450419741134786343)
    (Row.mk 82837 61440 55231 40960 61322797533 10000000000 18212566237268867668266254934)
    (Row.mk 55231 40960 10357 7680 30664115429 5000000000 3415081231263275388758875431)
    (Row.mk 10357 7680 165731 122880 30664115429 5000000000 54644900676120720294588316388)
    (Row.mk 165731 122880 5525 4096 30664115429 5000000000 1821616721317800524483907526) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C04
end

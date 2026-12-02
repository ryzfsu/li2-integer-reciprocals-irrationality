/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 33021 20480 39629 24576 15079128447 2500000000 12154361463036520431283400238)
    (Row.mk 39629 24576 49541 30720 15079128447 2500000000 15193847520387923686418648764)
    (Row.mk 49541 30720 66061 40960 15079128447 2500000000 20259657612946115583378222510)
    (Row.mk 66061 40960 99101 61440 60317787493 10000000000 30391277793522082115797972402)
    (Row.mk 99101 61440 198221 122880 60317787493 10000000000 60786138326170752869140392471)
    (Row.mk 198221 122880 413 256 60317787493 10000000000 126645252200457745748434154) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C03
end

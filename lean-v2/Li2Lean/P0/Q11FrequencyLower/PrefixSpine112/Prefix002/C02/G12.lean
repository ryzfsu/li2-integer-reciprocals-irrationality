/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7647 10240 91783 122880 165502497 39062500 40502447941444347713505516835)
    (Row.mk 91783 122880 45901 61440 165502497 39062500 20253062920399720784841314266)
    (Row.mk 45901 61440 30607 40960 165502497 39062500 13503267903158923627612625733)
    (Row.mk 30607 40960 287 384 8478292639 2000000000 126604629835889657999704583)
    (Row.mk 287 384 91859 122880 8478292639 2000000000 40517159354831552404583103360)
    (Row.mk 91859 122880 15313 20480 8478292639 2000000000 6753472855254284186467251906) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C02
end

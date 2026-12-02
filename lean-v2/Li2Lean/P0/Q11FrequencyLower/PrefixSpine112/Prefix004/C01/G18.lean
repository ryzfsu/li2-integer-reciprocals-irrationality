/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 20101 20480 24125 24576 52267069841 10000000000 9210887949358019339536183306)
    (Row.mk 24125 24576 30161 30720 52267069841 10000000000 11514519791830475641469572410)
    (Row.mk 30161 30720 40221 40960 52267069841 10000000000 15353906188995435744925535026)
    (Row.mk 40221 40960 60341 61440 26141774373 5000000000 23032678972894128299853217312)
    (Row.mk 60341 61440 120701 122880 26141774373 5000000000 46068997303732694964779020435)
    (Row.mk 120701 122880 503 512 26141774373 5000000000 191969319336769021014738044) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C01
end

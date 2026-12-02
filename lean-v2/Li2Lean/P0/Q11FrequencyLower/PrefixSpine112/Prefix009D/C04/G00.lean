/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2141 1280 41111 24576 60599600657 10000000000 12433682530395630647001128234)
    (Row.mk 41111 24576 102787 61440 60599600657 10000000000 31085995997187445567970505701)
    (Row.mk 102787 61440 68531 40960 60599600657 10000000000 20725190442762537650838318518)
    (Row.mk 68531 40960 51403 30720 60602538603 10000000000 15544787663429445957061068700)
    (Row.mk 51403 30720 205631 122880 60602538603 10000000000 62182729970666868565831083116)
    (Row.mk 205631 122880 6855 4096 60602538603 10000000000 2072876975971211054242096279) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C04
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15171 10240 182071 122880 30810694371 5000000000 57737361578055153632823378714)
    (Row.mk 182071 122880 18209 12288 30810694371 5000000000 5774095264498897759152129941)
    (Row.mk 18209 12288 60703 40960 30810694371 5000000000 19248181233777291341757954572)
    (Row.mk 60703 40960 11383 7680 12322859527 2000000000 3609258421692863669892766195)
    (Row.mk 11383 7680 182147 122880 12322859527 2000000000 57751725782252786957507408307)
    (Row.mk 182147 122880 30361 20480 12322859527 2000000000 9625886134472458922134696162) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C00
end

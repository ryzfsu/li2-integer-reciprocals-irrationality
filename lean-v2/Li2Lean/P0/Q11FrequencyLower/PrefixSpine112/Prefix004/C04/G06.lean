/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 20291 20480 24353 24576 26297204043 5000000000 9254553642374893697020926797)
    (Row.mk 24353 24576 15223 15360 26297204043 5000000000 5784550798632787652741958723)
    (Row.mk 15223 15360 40601 40960 26297204043 5000000000 15426681515225564045380304972)
    (Row.mk 40601 40960 60911 61440 26305325613 5000000000 23141841340861246395445970257)
    (Row.mk 60911 61440 121841 122880 26305325613 5000000000 46287320797204553196624352606)
    (Row.mk 121841 122880 2031 2048 26305325613 5000000000 771515981535462030194491817) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C04
end

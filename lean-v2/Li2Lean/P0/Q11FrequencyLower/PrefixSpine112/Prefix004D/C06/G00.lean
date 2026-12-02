/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2781 2560 133507 122880 55689679131 10000000000 48517420350340083247050800636)
    (Row.mk 133507 122880 66763 61440 55689679131 10000000000 24260523340452071690543267078)
    (Row.mk 66763 61440 8903 8192 55689679131 10000000000 3234978199574664365793671838)
    (Row.mk 8903 8192 33391 30720 3481466719 625000000 12132074822122887683123221574)
    (Row.mk 33391 30720 133583 122880 3481466719 625000000 48531925565522899070284955734)
    (Row.mk 133583 122880 22267 20480 3481466719 625000000 8089258637453001539605603393) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C06
end

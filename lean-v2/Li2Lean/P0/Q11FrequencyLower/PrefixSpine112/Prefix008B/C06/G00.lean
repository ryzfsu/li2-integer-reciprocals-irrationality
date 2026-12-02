/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 769 512 184579 122880 381403991 62500000 58211291578448241432630900159)
    (Row.mk 184579 122880 92299 61440 381403991 62500000 29107440632138928085009089642)
    (Row.mk 92299 61440 61539 40960 381403991 62500000 19406156979924368744564214240)
    (Row.mk 61539 40960 46159 30720 61007432717 10000000000 14555515151233975779101709063)
    (Row.mk 46159 30720 36931 24576 61007432717 10000000000 11645130051953631566806159821)
    (Row.mk 36931 24576 30779 20480 61007432717 10000000000 9704873317378630154283741134) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C06
end

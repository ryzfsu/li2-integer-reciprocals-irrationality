/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14829 10240 177967 122880 61884576787 10000000000 56961439499557682222971683761)
    (Row.mk 177967 122880 88993 61440 61884576787 10000000000 28482516450649079001561956135)
    (Row.mk 88993 61440 11867 8192 61884576787 10000000000 3797908419467267208004996021)
    (Row.mk 11867 8192 22253 15360 15470831061 2500000000 7121527458961539947256318526)
    (Row.mk 22253 15360 178043 122880 15470831061 2500000000 56975813040350178848375648757)
    (Row.mk 178043 122880 29677 20480 15470831061 2500000000 9496567732997445311607726779) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C07
end

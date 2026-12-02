/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 35149 20480 210913 122880 60913491859 10000000000 63177456394203906547932457307)
    (Row.mk 210913 122880 52733 30720 60913491859 10000000000 15795258350230888539350365716)
    (Row.mk 52733 30720 70317 40960 60913491859 10000000000 21061536799853071285847695495)
    (Row.mk 70317 40960 21097 12288 60917197619 10000000000 6318818739011225851953388982)
    (Row.mk 21097 12288 210989 122880 60917197619 10000000000 63191764372584060700601341543)
    (Row.mk 210989 122880 1099 640 60917197619 10000000000 329142402848833295021429289) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C07
end

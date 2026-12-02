/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 10829 20480 64993 122880 14845832927 5000000000 35281588220487523019107915092)
    (Row.mk 64993 122880 16253 30720 14845832927 5000000000 8821329857636961770011597191)
    (Row.mk 16253 30720 21677 40960 14845832927 5000000000 11763016864733004922096682636)
    (Row.mk 21677 40960 6505 12288 29724784933 10000000000 3529278171145574524835616983)
    (Row.mk 6505 12288 65069 122880 29724784933 10000000000 35296512782332751290052584847)
    (Row.mk 65069 122880 339 640 29724784933 10000000000 183855436493983016937796099) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C07
end

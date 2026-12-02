/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8583 5120 206011 122880 15155842983 2500000000 62254314530873256803901305535)
    (Row.mk 206011 122880 20603 12288 15155842983 2500000000 6225789367005729954382338044)
    (Row.mk 20603 12288 68683 40960 15155842983 2500000000 20753824266930798593706696599)
    (Row.mk 68683 40960 51517 30720 60626385929 10000000000 15566262980770000626826557123)
    (Row.mk 51517 30720 206087 122880 60626385929 10000000000 62268631036921576375474054800)
    (Row.mk 206087 122880 34351 20480 60626385929 10000000000 10378701690386428950065420181) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C05
end

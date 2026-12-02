/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3769 2560 180931 122880 30868880413 5000000000 57521878105606782185276324233)
    (Row.mk 180931 122880 18095 12288 30868880413 5000000000 5752546981163084336868669253)
    (Row.mk 18095 12288 60323 40960 30868880413 5000000000 19176353835648171330209287731)
    (Row.mk 60323 40960 45247 30720 3858309283 625000000 14383163297887449990511338610)
    (Row.mk 45247 30720 181007 122880 3858309283 625000000 57536244865448706687031145715)
    (Row.mk 181007 122880 30171 20480 3858309283 625000000 9589972754773873177164266754) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C06
end

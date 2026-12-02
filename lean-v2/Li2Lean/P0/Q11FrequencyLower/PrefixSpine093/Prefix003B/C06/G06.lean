/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18619 20480 111733 122880 49551441861 10000000000 44348812435674794466374316386)
    (Row.mk 111733 122880 13969 15360 49551441861 10000000000 5544057774210502567475563001)
    (Row.mk 13969 15360 37257 40960 49551441861 10000000000 14785370642774883387392473396)
    (Row.mk 37257 40960 11179 12288 49569772497 10000000000 4435976163960245134302363335)
    (Row.mk 11179 12288 111809 122880 49569772497 10000000000 44363411327523190156855417070)
    (Row.mk 111809 122880 9319 10240 49569772497 10000000000 3697255082674385895332749920) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C06
end

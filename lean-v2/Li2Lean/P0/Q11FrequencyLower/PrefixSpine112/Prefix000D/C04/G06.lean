/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12387 20480 74341 122880 17322645669 5000000000 37112013725610024692458709181)
    (Row.mk 74341 122880 1859 3072 17322645669 5000000000 927893094048275544527937026)
    (Row.mk 1859 3072 24793 40960 17322645669 5000000000 12373144586125326010194731755)
    (Row.mk 24793 40960 37199 61440 34673291353 10000000000 18561571857478424391833885321)
    (Row.mk 37199 61440 74417 122880 34673291353 10000000000 37126853631685584476119771054)
    (Row.mk 74417 122880 6203 10240 34673291353 10000000000 3094213625714510886601180729) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C04
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2249 2560 107971 122880 48314930043 10000000000 43625692259475010811618894388)
    (Row.mk 107971 122880 10799 12288 48314930043 10000000000 4362934676069904651181427776)
    (Row.mk 10799 12288 36003 40960 48314930043 10000000000 14544333745791061247242529526)
    (Row.mk 36003 40960 27007 30720 24167029799 5000000000 10909163922375897626494947678)
    (Row.mk 27007 30720 108047 122880 24167029799 5000000000 43640310117096432701732089224)
    (Row.mk 108047 122880 18011 20480 24167029799 5000000000 7273994086692979019933820534) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C06
end

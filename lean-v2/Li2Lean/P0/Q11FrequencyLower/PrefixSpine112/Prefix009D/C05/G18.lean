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

theorem g18 : chainSix packedCoefficients
    (Row.mk 34389 20480 206353 122880 12128319079 2000000000 62318737744685081573483462637)
    (Row.mk 206353 122880 51593 30720 12128319079 2000000000 15580579183002682779616763742)
    (Row.mk 51593 30720 68797 40960 12128319079 2000000000 20775298570304536103436015870)
    (Row.mk 68797 40960 20641 12288 60644664937 10000000000 6232947468139516406406916447)
    (Row.mk 20641 12288 206429 122880 60644664937 10000000000 62333053643456848958171365588)
    (Row.mk 206429 122880 4301 2560 60644664937 10000000000 1298679845772919025718592618) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C05
end

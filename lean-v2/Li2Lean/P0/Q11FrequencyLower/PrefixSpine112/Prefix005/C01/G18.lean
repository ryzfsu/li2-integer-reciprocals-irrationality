/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22533 20480 135217 122880 5609804359 1000000000 48843719085883909638501206671)
    (Row.mk 135217 122880 33809 30720 5609804359 1000000000 12211835956497402576176580290)
    (Row.mk 33809 30720 9017 8192 5609804359 1000000000 3256731236573490953015463532)
    (Row.mk 9017 8192 67637 61440 5611146681 1000000000 24427296626863032615210504150)
    (Row.mk 67637 61440 135293 122880 5611146681 1000000000 48858217941364605556389375122)
    (Row.mk 135293 122880 2819 2560 5611146681 1000000000 1017955054406705761364070642) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C01
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31311 20480 37577 24576 60510991903 10000000000 11767148600469177307862913897)
    (Row.mk 37577 24576 367 240 60510991903 10000000000 114920568199921657221003747)
    (Row.mk 367 240 62641 40960 60510991903 10000000000 19614306274788358546955689182)
    (Row.mk 62641 40960 93971 61440 12101216027 2000000000 29423253360181639350185213684)
    (Row.mk 93971 61440 187961 122880 12101216027 2000000000 58850094606356327954020726732)
    (Row.mk 187961 122880 3133 2048 12101216027 2000000000 980894708039100887145929440) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C05
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1869 2560 89731 122880 41537475031 10000000000 40105052419831206694078195434)
    (Row.mk 89731 122880 8975 12288 41537475031 10000000000 4010873368224052286782485094)
    (Row.mk 8975 12288 29923 40960 41537475031 10000000000 13370804971017052041303140571)
    (Row.mk 29923 40960 22447 30720 41560815067 10000000000 10029024028067951341997152312)
    (Row.mk 22447 30720 89807 122880 41560815067 10000000000 40119777279911166238404121696)
    (Row.mk 89807 122880 14971 20480 41560815067 10000000000 6687243069329655184624992577) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C06
end

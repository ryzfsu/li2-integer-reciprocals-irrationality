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

theorem g12 : chainSix packedCoefficients
    (Row.mk 9319 10240 111847 122880 49588091127 10000000000 44370710633316535311390379699)
    (Row.mk 111847 122880 55933 61440 49588091127 10000000000 22187180125600332066730360185)
    (Row.mk 55933 61440 7459 8192 49588091127 10000000000 2958533989716718370193420104)
    (Row.mk 7459 8192 3497 3840 198425591 40000000 1386926856780394561922439108)
    (Row.mk 3497 3840 111923 122880 198425591 40000000 44385308964871969901049644913)
    (Row.mk 111923 122880 18657 20480 198425591 40000000 7398159748242426643998528867) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C06
end

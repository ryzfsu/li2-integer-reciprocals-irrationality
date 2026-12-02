/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 949 1024 113899 122880 25119792453 5000000000 44764735705803490875365865815)
    (Row.mk 113899 122880 56959 61440 25119792453 5000000000 22384191418242309814640592643)
    (Row.mk 56959 61440 37979 40960 25119792453 5000000000 14924009981480812471505373083)
    (Row.mk 37979 40960 28489 30720 10051492179 2000000000 11193919257420624217150610073)
    (Row.mk 28489 30720 22795 24576 10051492179 2000000000 8955864818442069757107115100)
    (Row.mk 22795 24576 18999 20480 10051492179 2000000000 7463828522005257019425573532) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C03
end

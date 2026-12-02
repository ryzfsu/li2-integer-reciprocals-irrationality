/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23787 20480 142741 122880 57762414099 10000000000 50277786887519188817255586120)
    (Row.mk 142741 122880 3569 3072 57762414099 10000000000 1257035124832862114963598281)
    (Row.mk 3569 3072 47593 40960 57762414099 10000000000 16761674361023761735700974971)
    (Row.mk 47593 40960 71399 61440 57774180239 10000000000 25144320578396526190916047320)
    (Row.mk 71399 61440 142817 122880 57774180239 10000000000 50292259214483246850127708923)
    (Row.mk 142817 122880 11903 10240 57774180239 10000000000 4191323104678777360688135483) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C02
end

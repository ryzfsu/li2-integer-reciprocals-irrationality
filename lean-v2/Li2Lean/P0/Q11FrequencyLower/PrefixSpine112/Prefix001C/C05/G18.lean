/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2865 4096 85969 122880 1598567819 400000000 39375528292090738104295188053)
    (Row.mk 85969 122880 21497 30720 1598567819 400000000 9844803996703413573851523113)
    (Row.mk 21497 30720 28669 40960 1598567819 400000000 13127634549383004642417150922)
    (Row.mk 28669 40960 43013 61440 19994263043 5000000000 19693295638053097481523968402)
    (Row.mk 43013 61440 17209 24576 19994263043 5000000000 7878055774138914353874242908)
    (Row.mk 17209 24576 1793 2560 19994263043 5000000000 820707633998406564956640920) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C05
end

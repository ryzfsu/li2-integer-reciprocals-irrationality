/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 35111 20480 42137 24576 30449369033 5000000000 12626906336503384852365544368)
    (Row.mk 42137 24576 13169 7680 30449369033 5000000000 3946131799146976571017688023)
    (Row.mk 13169 7680 70241 40960 30449369033 5000000000 21047228627361946375412984944)
    (Row.mk 70241 40960 105371 61440 7612802009 1250000000 31572631484860471438670036351)
    (Row.mk 105371 61440 210761 122880 7612802009 1250000000 63148840049258312720192030344)
    (Row.mk 210761 122880 3513 2048 7612802009 1250000000 1052540285344988744507544005) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C07
end

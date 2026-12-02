/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 34693 20480 208177 122880 12148838151 2000000000 62662282326299935736824870851)
    (Row.mk 208177 122880 52049 30720 12148838151 2000000000 15666465127901959526639648271)
    (Row.mk 52049 30720 13881 8192 12148838151 2000000000 4177962579242048990344356717)
    (Row.mk 13881 8192 104117 61440 12149507337 2000000000 31336508428685022512378871643)
    (Row.mk 104117 61440 208253 122880 12149507337 2000000000 62676595017827187330114611241)
    (Row.mk 208253 122880 4339 2560 12149507337 2000000000 1305836941041741253307840462) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C01
end

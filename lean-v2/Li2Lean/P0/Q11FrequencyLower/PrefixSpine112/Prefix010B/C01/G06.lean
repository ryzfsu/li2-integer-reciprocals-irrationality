/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 35263 20480 211597 122880 60958410113 10000000000 63306223552982678738154334707)
    (Row.mk 211597 122880 6613 3840 60958410113 10000000000 1978431258423169818181118700)
    (Row.mk 6613 3840 14109 8192 60958410113 10000000000 4220891798537695195707044560)
    (Row.mk 14109 8192 105827 61440 6096219693 1000000000 31658476839278010812724875972)
    (Row.mk 105827 61440 211673 122880 6096219693 1000000000 63320530371014576566486729735)
    (Row.mk 211673 122880 17641 10240 6096219693 1000000000 5277008921286871146938135866) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C01
end

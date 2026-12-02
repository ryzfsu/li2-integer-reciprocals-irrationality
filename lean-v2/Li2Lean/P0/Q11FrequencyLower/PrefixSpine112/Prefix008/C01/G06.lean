/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29791 20480 35753 24576 3866383499 625000000 11422470580009855183103357146)
    (Row.mk 35753 24576 5587 3840 3866383499 625000000 1784873307510508936895214679)
    (Row.mk 5587 3840 59601 40960 3866383499 625000000 19039846256560289233431602700)
    (Row.mk 59601 40960 89411 61440 30930055853 5000000000 28561565844042542922117340820)
    (Row.mk 89411 61440 178841 122880 30930055853 5000000000 57126724595551004656509097080)
    (Row.mk 178841 122880 2981 2048 30930055853 5000000000 952171958201344797593307591) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C01
end

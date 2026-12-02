/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3947 5120 94747 122880 43536892267 10000000000 41075834459267810263689233615)
    (Row.mk 94747 122880 47383 61440 43536892267 10000000000 20539753836005427977812202954)
    (Row.mk 47383 61440 6319 8192 43536892267 10000000000 2738878723689525190683263700)
    (Row.mk 6319 8192 23701 30720 43558993359 10000000000 10271713502317941013512619317)
    (Row.mk 23701 30720 94823 122880 43558993359 10000000000 41090527133805399729869605724)
    (Row.mk 94823 122880 15807 20480 43558993359 10000000000 6849033371491944533040863754) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C01
end

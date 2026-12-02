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

theorem g06 : chainSix packedCoefficients
    (Row.mk 6931 4096 207949 122880 15182722233 2500000000 62619343455857690295837538249)
    (Row.mk 207949 122880 6499 3840 15182722233 2500000000 1956966304396764521362665486)
    (Row.mk 6499 3840 69329 40960 15182722233 2500000000 20875500005744393126041477383)
    (Row.mk 69329 40960 104003 61440 30367101027 5000000000 31315039142734628678479382039)
    (Row.mk 104003 61440 41605 24576 30367101027 5000000000 12526731309081224253838410314)
    (Row.mk 41605 24576 17337 10240 30367101027 5000000000 5219769566420432786293642434) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C01
end

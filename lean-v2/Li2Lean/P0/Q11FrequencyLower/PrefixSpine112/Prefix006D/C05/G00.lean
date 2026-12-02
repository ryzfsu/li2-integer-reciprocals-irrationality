/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6759 5120 32447 24576 7620011501 1250000000 10796421629273649321029560518)
    (Row.mk 32447 24576 81127 61440 7620011501 1250000000 26992855725571452557355773354)
    (Row.mk 81127 61440 54091 40960 7620011501 1250000000 17996438247653074810980309651)
    (Row.mk 54091 40960 40573 30720 30483352753 5000000000 13498229505454949734431261776)
    (Row.mk 40573 30720 162311 122880 30483352753 5000000000 53996521287727222305117245189)
    (Row.mk 162311 122880 5411 4096 30483352753 5000000000 1800004151356136250319183112) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C05
end

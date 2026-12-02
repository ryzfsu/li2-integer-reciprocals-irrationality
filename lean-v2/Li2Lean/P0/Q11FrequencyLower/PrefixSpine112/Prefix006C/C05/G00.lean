/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6607 5120 158587 122880 60499605141 10000000000 53290030387535074250684994871)
    (Row.mk 158587 122880 79303 61440 60499605141 10000000000 26646818114617332260334518199)
    (Row.mk 79303 61440 10575 8192 60499605141 10000000000 3553149470497633164424878538)
    (Row.mk 10575 8192 39661 30720 12101469023 2000000000 13325211968056826698665079837)
    (Row.mk 39661 30720 158663 122880 12101469023 2000000000 53304453673525825462491328728)
    (Row.mk 158663 122880 26447 20480 12101469023 2000000000 8884676576893797612864261369) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C05
end

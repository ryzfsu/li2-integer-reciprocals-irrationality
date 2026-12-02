/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 28613 20480 171697 122880 6177106751 1000000000 55775001654164605224326913627)
    (Row.mk 171697 122880 42929 30720 6177106751 1000000000 13944649703243269558194370833)
    (Row.mk 42929 30720 11449 8192 6177106751 1000000000 3718813064002202318690372634)
    (Row.mk 11449 8192 85877 61440 15443484313 2500000000 27892896547673373775037149357)
    (Row.mk 85877 61440 171773 122880 15443484313 2500000000 55789390218916488631382752681)
    (Row.mk 171773 122880 3579 2560 15443484313 2500000000 1162353902723844365007547820) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C01
end

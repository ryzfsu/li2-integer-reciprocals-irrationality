/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31767 20480 190621 122880 2413814539 400000000 59352300742109910964230063540)
    (Row.mk 190621 122880 2383 1536 2413814539 400000000 741948590443576283378629115)
    (Row.mk 2383 1536 63553 40960 2413814539 400000000 19786491239704174368195860629)
    (Row.mk 63553 40960 95339 61440 3771447431 625000000 29681530096495469698059957180)
    (Row.mk 95339 61440 190697 122880 3771447431 625000000 59366646657123118242057876346)
    (Row.mk 190697 122880 15893 10240 3771447431 625000000 4947519425959235492323150442) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C03
end

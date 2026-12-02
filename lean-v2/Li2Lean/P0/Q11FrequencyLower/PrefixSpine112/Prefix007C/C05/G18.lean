/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 28917 20480 173521 122880 12369639261 2000000000 56120275649304021341381086726)
    (Row.mk 173521 122880 8677 6144 12369639261 2000000000 2806193584526709349201691068)
    (Row.mk 8677 6144 57853 40960 12369639261 2000000000 18709155906743778282377081939)
    (Row.mk 57853 40960 86789 61440 15462523921 2500000000 28065531869198840757385793099)
    (Row.mk 86789 61440 173597 122880 15462523921 2500000000 56134659745035442995963878864)
    (Row.mk 173597 122880 3617 2560 15462523921 2500000000 1169546994586392390100348178) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C05
end

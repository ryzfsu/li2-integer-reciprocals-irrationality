/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 10487 20480 62941 122880 28455257911 10000000000 34878341154130455719094511823)
    (Row.mk 62941 122880 787 1536 28455257911 10000000000 436025968305264655254046161)
    (Row.mk 787 1536 20993 40960 28455257911 10000000000 11628604575558188330624828092)
    (Row.mk 20993 40960 31499 61440 28491093881 10000000000 17444774970453033069242722622)
    (Row.mk 31499 61440 63017 122880 28491093881 10000000000 34893286107131101756727162919)
    (Row.mk 63017 122880 5253 10240 28491093881 10000000000 2908085185447090911571586851) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C03
end

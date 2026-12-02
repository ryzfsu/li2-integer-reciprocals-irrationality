/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13879 10240 166567 122880 7675898639 1250000000 54803331280967230763585734729)
    (Row.mk 166567 122880 83293 61440 7675898639 1250000000 27403465848517764909689527149)
    (Row.mk 83293 61440 11107 8192 7675898639 1250000000 3654035473381286908130546559)
    (Row.mk 11107 8192 5207 3840 61412281299 10000000000 1712941640375656017547185845)
    (Row.mk 5207 3840 166643 122880 61412281299 10000000000 54817732870943036378696828615)
    (Row.mk 166643 122880 27777 20480 61412281299 10000000000 9136888872914645694145986208) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C06
end

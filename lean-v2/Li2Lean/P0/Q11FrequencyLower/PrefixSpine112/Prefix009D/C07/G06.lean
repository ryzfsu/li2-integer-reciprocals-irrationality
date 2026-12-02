/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 34503 20480 207037 122880 60679025653 10000000000 62447575992401623480652402425)
    (Row.mk 207037 122880 12941 7680 60679025653 10000000000 3903197167338696685913286823)
    (Row.mk 12941 7680 13805 8192 60679025653 10000000000 4163648890271061311687702068)
    (Row.mk 13805 8192 103547 61440 60682202647 10000000000 31229156011171690220294312502)
    (Row.mk 103547 61440 207113 122880 60682202647 10000000000 62461890682252967795145117080)
    (Row.mk 207113 122880 17261 10240 60682202647 10000000000 5205455777816343327556787549) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C07
end

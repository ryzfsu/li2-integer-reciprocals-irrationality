/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3807 2560 36551 24576 61525960337 10000000000 11573326665893268751302912255)
    (Row.mk 36551 24576 91387 61440 61525960337 10000000000 28935112008183989904424850880)
    (Row.mk 91387 61440 60931 40960 61525960337 10000000000 19291271564249834809055236897)
    (Row.mk 60931 40960 45703 30720 15379214403 2500000000 14469351339653218898491225181)
    (Row.mk 45703 30720 182831 122880 15379214403 2500000000 57880996013960050800158535006)
    (Row.mk 182831 122880 6095 4096 15379214403 2500000000 1929486221959766234840761811) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C02
end

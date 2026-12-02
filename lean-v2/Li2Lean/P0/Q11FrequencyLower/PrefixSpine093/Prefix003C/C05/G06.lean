/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 19151 20480 22985 24576 25279765241 5000000000 8992329676534700255704297801)
    (Row.mk 22985 24576 449 480 25279765241 5000000000 175645680836703828125731901)
    (Row.mk 449 480 38321 40960 25279765241 5000000000 14989646727764257090471063064)
    (Row.mk 38321 40960 57491 61440 50577192173 10000000000 22486293024984364641700248835)
    (Row.mk 57491 61440 115001 122880 50577192173 10000000000 44976231894229506425303143878)
    (Row.mk 115001 122880 1917 2048 50577192173 10000000000 749664628601342554749746565) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C05
end

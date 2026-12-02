/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9509 10240 114127 122880 25155508693 5000000000 44808499775459180312409579957)
    (Row.mk 114127 122880 57073 61440 25155508693 5000000000 22406073316913323163233369156)
    (Row.mk 57073 61440 7611 8192 25155508693 5000000000 2987719564635820767998073708)
    (Row.mk 7611 8192 14273 15360 12582211429 2500000000 5602430035324588307416650909)
    (Row.mk 14273 15360 114203 122880 12582211429 2500000000 44823087073010359876746799355)
    (Row.mk 114203 122880 19037 20480 12582211429 2500000000 7471122306797299778493817075) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C03
end

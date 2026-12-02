/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18771 20480 22529 24576 24921646237 5000000000 8904794911945847140999664923)
    (Row.mk 22529 24576 14083 15360 24921646237 5000000000 5565952900314854854913223432)
    (Row.mk 14083 15360 37561 40960 24921646237 5000000000 14843757274071513828956196829)
    (Row.mk 37561 40960 56351 61440 12465357823 2500000000 22267460209411009850476426486)
    (Row.mk 56351 61440 112721 122880 12465357823 2500000000 44538568992346947638985264961)
    (Row.mk 112721 122880 1879 2048 12465357823 2500000000 742370292379916626055982782) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C00
end

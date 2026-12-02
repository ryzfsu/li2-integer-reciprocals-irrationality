/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 465 512 111619 122880 49514744567 10000000000 44326913396555659999159618580)
    (Row.mk 111619 122880 55819 61440 49514744567 10000000000 22165281647448850722157943177)
    (Row.mk 55819 61440 37219 40960 49514744567 10000000000 14778071056612165899841005651)
    (Row.mk 37219 40960 27919 30720 24766549611 5000000000 11084465755344457100449180545)
    (Row.mk 27919 30720 22339 24576 24766549611 5000000000 8868302569905494249633573667)
    (Row.mk 22339 24576 18619 20480 24766549611 5000000000 7390860442381866999418552353) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C06
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29107 20480 174661 122880 61879835679 10000000000 56336017785244591379119013365)
    (Row.mk 174661 122880 4367 3072 61879835679 10000000000 1408490328459936404466832983)
    (Row.mk 4367 3072 58233 40960 61879835679 10000000000 18781069493383095586329036755)
    (Row.mk 58233 40960 87359 61440 61881055433 10000000000 28173401905251132765162617425)
    (Row.mk 87359 61440 174737 122880 61881055433 10000000000 56350399129458574339056008872)
    (Row.mk 174737 122880 14563 10240 61881055433 10000000000 4696166203085032872319625692) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C00
end

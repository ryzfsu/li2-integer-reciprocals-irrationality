/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 28119 20480 168733 122880 15396231721 2500000000 55213699526549841522302922588)
    (Row.mk 168733 122880 10547 7680 15396231721 2500000000 3451081159146629668079274371)
    (Row.mk 10547 7680 56257 40960 15396231721 2500000000 18406965851343951840200038852)
    (Row.mk 56257 40960 16879 12288 61589152073 10000000000 5522449654960955174875873654)
    (Row.mk 16879 12288 168809 122880 61589152073 10000000000 55228095533081530481057325202)
    (Row.mk 168809 122880 14069 10240 61589152073 10000000000 4602641208704179849989188865) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C03
end

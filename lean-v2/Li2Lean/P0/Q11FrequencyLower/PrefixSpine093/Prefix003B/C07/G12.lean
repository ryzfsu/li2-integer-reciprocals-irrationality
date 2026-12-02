/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9357 10240 112303 122880 49734208161 10000000000 44458295033977327467447528417)
    (Row.mk 112303 122880 56161 61440 49734208161 10000000000 22230972046714955281418946227)
    (Row.mk 56161 61440 37447 40960 49734208161 10000000000 14821864376562033034313248095)
    (Row.mk 37447 40960 2809 3072 2487620941 500000000 1111731053568790085110310229)
    (Row.mk 2809 3072 112379 122880 2487620941 500000000 44472891132632131873498178061)
    (Row.mk 112379 122880 18733 20480 2487620941 500000000 7412756683222231834472625894) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C07
end

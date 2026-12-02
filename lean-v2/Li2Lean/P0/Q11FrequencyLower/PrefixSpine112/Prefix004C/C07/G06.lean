/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4347 4096 130429 122880 10985439073 2000000000 47929716224116791153019688292)
    (Row.mk 130429 122880 8153 7680 10985439073 2000000000 2995834093738397032468349788)
    (Row.mk 8153 7680 43489 40960 10985439073 2000000000 15978991585666364226242494297)
    (Row.mk 43489 40960 65243 61440 27470816861 5000000000 23970301997837608035100612063)
    (Row.mk 65243 61440 26101 24576 27470816861 5000000000 9588846643169385167780149507)
    (Row.mk 26101 24576 10877 10240 27470816861 5000000000 3995655201459868652985346957) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C07
end

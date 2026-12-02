/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 17251 20480 20705 24576 46784877859 10000000000 8553970071354745772665090376)
    (Row.mk 20705 24576 12943 15360 46784877859 10000000000 5346688847117770892987465976)
    (Row.mk 12943 15360 34521 40960 46784877859 10000000000 14259057057019133837285767237)
    (Row.mk 34521 40960 51791 61440 23402486209 5000000000 21390415769563059712233634220)
    (Row.mk 51791 61440 103601 122880 23402486209 5000000000 42784491881155006002875813067)
    (Row.mk 103601 122880 1727 2048 23402486209 5000000000 713135869952512400552435557) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C04
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 30019 20480 180133 122880 15448991909 2500000000 57371016754471509637515514498)
    (Row.mk 180133 122880 22519 15360 15448991909 2500000000 7171826114018756120841497747)
    (Row.mk 22519 15360 60057 40960 15448991909 2500000000 19126067019677829877375281229)
    (Row.mk 60057 40960 18019 12288 15448085033 2500000000 5738179319512385897954301059)
    (Row.mk 18019 12288 180209 122880 15448085033 2500000000 57385385320423183841118045539)
    (Row.mk 180209 122880 15019 10240 15448085033 2500000000 4782414786244457544619895656) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C04
end

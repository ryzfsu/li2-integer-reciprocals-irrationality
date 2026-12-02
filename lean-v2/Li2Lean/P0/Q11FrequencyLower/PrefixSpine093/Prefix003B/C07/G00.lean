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

theorem g00 : chainSix packedCoefficients
    (Row.mk 4669 5120 22415 24576 49661245609 10000000000 8882900901829277693726896807)
    (Row.mk 22415 24576 56047 61440 49661245609 10000000000 22209076923700903715460152779)
    (Row.mk 56047 61440 37371 40960 49661245609 10000000000 14807267720797386242934673881)
    (Row.mk 37371 40960 28033 30720 1987180169 400000000 11106363113530793916888122358)
    (Row.mk 28033 30720 112151 122880 1987180169 400000000 44429101722600589632221097863)
    (Row.mk 112151 122880 3739 4096 1987180169 400000000 1481091698927671002949076916) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C07
end

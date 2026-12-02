/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1765 2048 105919 122880 11904525477 2500000000 43230860282652153268898247044)
    (Row.mk 105919 122880 52969 61440 11904525477 2500000000 21617258736015244466460572723)
    (Row.mk 52969 61440 35319 40960 11904525477 2500000000 14412724878726725418307694047)
    (Row.mk 35319 40960 13247 15360 47637673593 10000000000 5405228971888452043699795951)
    (Row.mk 13247 15360 21199 24576 47637673593 10000000000 8649097777763841624442305930)
    (Row.mk 21199 24576 17669 20480 47637673593 10000000000 7208190996220224711594795120) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C01
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5639 4096 169189 122880 30809025667 5000000000 55300072663960249443235039469)
    (Row.mk 169189 122880 21151 15360 30809025667 5000000000 6912958924219732203911986089)
    (Row.mk 21151 15360 56409 40960 30809025667 5000000000 18435756703833888981300338767)
    (Row.mk 56409 40960 84623 61440 7702760277 1250000000 27655434408597015083722995986)
    (Row.mk 84623 61440 33853 24576 7702760277 1250000000 11062893502167459893633668382)
    (Row.mk 33853 24576 14107 10240 7702760277 1250000000 4609838849369485532696199492) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C04
end

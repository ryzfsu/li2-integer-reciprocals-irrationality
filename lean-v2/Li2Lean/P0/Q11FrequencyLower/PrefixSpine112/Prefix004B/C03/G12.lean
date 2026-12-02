/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10421 10240 125071 122880 10703370493 2000000000 46905505521715782505684070998)
    (Row.mk 125071 122880 12509 12288 10703370493 2000000000 4690914019082863976004271226)
    (Row.mk 12509 12288 41703 40960 10703370493 2000000000 15637591613396463582507446226)
    (Row.mk 41703 40960 15641 15360 53532407169 10000000000 5864551183725328262437070011)
    (Row.mk 15641 15360 125147 122880 53532407169 10000000000 46920044079672934999960691712)
    (Row.mk 125147 122880 20861 20480 53532407169 10000000000 7820613111634150864351937101) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C03
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3663 4096 109909 122880 48958505503 10000000000 43998325977965944466542196320)
    (Row.mk 109909 122880 13741 15360 48958505503 10000000000 5500247250814216728153466809)
    (Row.mk 13741 15360 36649 40960 48958505503 10000000000 14668543337043353687530829702)
    (Row.mk 36649 40960 54983 61440 48977221813 10000000000 22004640995910441931718752774)
    (Row.mk 54983 61440 21997 24576 48977221813 10000000000 8802586789718431579235974830)
    (Row.mk 21997 24576 9167 10240 48977221813 10000000000 3668048823454153067810131522) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C02
end

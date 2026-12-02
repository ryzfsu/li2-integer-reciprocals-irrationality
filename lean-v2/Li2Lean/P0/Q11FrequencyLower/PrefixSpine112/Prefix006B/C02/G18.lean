/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25649 20480 153913 122880 5980995213 1000000000 52402577119731450065340380076)
    (Row.mk 153913 122880 38483 30720 5980995213 1000000000 13101546589992268677601563990)
    (Row.mk 38483 30720 51317 40960 5980995213 1000000000 17469931862013665144120595018)
    (Row.mk 51317 40960 15397 12288 59818994997 10000000000 5241340479795013861395906061)
    (Row.mk 15397 12288 153989 122880 59818994997 10000000000 52417013995699429820475574501)
    (Row.mk 153989 122880 6417 5120 59818994997 10000000000 2184192632470491408333480844) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C02
end

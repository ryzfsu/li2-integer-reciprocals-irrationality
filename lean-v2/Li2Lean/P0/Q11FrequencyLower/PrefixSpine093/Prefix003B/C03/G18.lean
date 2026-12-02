/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 18429 20480 110593 122880 307389397 62500000 44129783971284645990765180761)
    (Row.mk 110593 122880 27653 30720 307389397 62500000 11033358785509698608223608065)
    (Row.mk 27653 30720 36877 40960 307389397 62500000 14712362096358231087137665359)
    (Row.mk 36877 40960 11065 12288 49200874861 10000000000 4414073741239822811542773895)
    (Row.mk 11065 12288 110669 122880 49200874861 10000000000 44144388512015282648654233347)
    (Row.mk 110669 122880 1153 1280 49200874861 10000000000 459875412374288943023638881) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C03
end

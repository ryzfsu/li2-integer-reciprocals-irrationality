/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 24509 20480 147073 122880 58619169417 10000000000 51102306604137167574566402789)
    (Row.mk 147073 122880 36773 30720 58619169417 10000000000 12776480285201708238473605024)
    (Row.mk 36773 30720 49037 40960 58619169417 10000000000 17036511887400605535810103893)
    (Row.mk 49037 40960 14713 12288 58629928073 10000000000 5111315016832535903182030012)
    (Row.mk 14713 12288 147149 122880 58629928073 10000000000 51116764659180699793469229521)
    (Row.mk 147149 122880 1533 1280 58629928073 10000000000 532503949320532057592490722) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C03
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14601 10240 175231 122880 30945200633 5000000000 56443873429225808306466821544)
    (Row.mk 175231 122880 17525 12288 30945200633 5000000000 5644746844129471061424767557)
    (Row.mk 17525 12288 58423 40960 30945200633 5000000000 18817021147342602153991122745)
    (Row.mk 58423 40960 21911 15360 7736406851 1250000000 7056832303928407677860553767)
    (Row.mk 21911 15360 175307 122880 7736406851 1250000000 56458253409495240511821993957)
    (Row.mk 175307 122880 29221 20480 7736406851 1250000000 9410308062705651364234984904) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C01
end

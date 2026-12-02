/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1527 2560 14663 24576 2133595067 625000000 7382322443000640015558870055)
    (Row.mk 14663 24576 36667 61440 2133595067 625000000 18457662211260568448974849931)
    (Row.mk 36667 61440 24451 40960 2133595067 625000000 12306345529836695070966936857)
    (Row.mk 24451 40960 18343 30720 8541480247 2500000000 9230687178995567306033098403)
    (Row.mk 18343 30720 73391 122880 8541480247 2500000000 36926460801949908084257999237)
    (Row.mk 73391 122880 2447 4096 8541480247 2500000000 1231005761580840529989718437) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C02
end

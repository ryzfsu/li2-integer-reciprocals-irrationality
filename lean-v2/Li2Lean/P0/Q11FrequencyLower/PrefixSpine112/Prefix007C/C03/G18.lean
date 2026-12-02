/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5753 4096 172609 122880 12362700419 2000000000 55947652063837906357712044392)
    (Row.mk 172609 122880 43157 30720 12362700419 2000000000 13987812165317736857380692777)
    (Row.mk 43157 30720 57549 40960 12362700419 2000000000 18651615082354631553983350197)
    (Row.mk 57549 40960 86333 61440 772698781 125000000 27979220910609496233408206410)
    (Row.mk 86333 61440 34537 24576 772698781 125000000 11192407676747696934341292924)
    (Row.mk 34537 24576 1799 1280 772698781 125000000 582975363902339734584992525) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C03
end

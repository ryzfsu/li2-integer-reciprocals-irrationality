/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 10449 20480 62713 122880 28310694279 10000000000 34833501678103758635542691360)
    (Row.mk 62713 122880 15683 30720 28310694279 10000000000 8709309641512149827984933691)
    (Row.mk 15683 30720 20917 40960 28310694279 10000000000 11613658468590130319048793131)
    (Row.mk 20917 40960 6277 12288 7086756999 2500000000 3484471219728464827572715952)
    (Row.mk 6277 12288 62789 122880 7086756999 2500000000 34848448940606879117586849741)
    (Row.mk 62789 122880 2617 5120 7086756999 2500000000 1452174401489691020077485800) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C02
end

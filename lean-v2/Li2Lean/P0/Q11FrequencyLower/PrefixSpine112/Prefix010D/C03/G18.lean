/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 36669 20480 220033 122880 61580485471 10000000000 64893514763786823822510746567)
    (Row.mk 220033 122880 55013 30720 61580485471 10000000000 16224272010614621448633283178)
    (Row.mk 55013 30720 73357 40960 61580485471 10000000000 21633553771223546500480732133)
    (Row.mk 73357 40960 22009 12288 30792524253 5000000000 6490423457742451698208628529)
    (Row.mk 22009 12288 220109 122880 30792524253 5000000000 64907807833721350001440762200)
    (Row.mk 220109 122880 2293 1280 30792524253 5000000000 676160219610024688027966682) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C03
end

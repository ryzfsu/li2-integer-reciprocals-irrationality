/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 28499 20480 171013 122880 61734445431 10000000000 55645496093326309446639601339)
    (Row.mk 171013 122880 21379 15360 61734445431 10000000000 6956136709575000677754509443)
    (Row.mk 21379 15360 57017 40960 61734445431 10000000000 18550897082680990457831419222)
    (Row.mk 57017 40960 17107 12288 7717206143 1250000000 5565628880765750148361572129)
    (Row.mk 17107 12288 171089 122880 7717206143 1250000000 55659886355445889334324840456)
    (Row.mk 171089 122880 14259 10240 7717206143 1250000000 4638623657617535658922314445) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C00
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5163 5120 123931 122880 13300819791 2500000000 46687389054105602988263096123)
    (Row.mk 123931 122880 12395 12288 13300819791 2500000000 4669102491680077909557097949)
    (Row.mk 12395 12288 41323 40960 13300819791 2500000000 15564886919821913416931313830)
    (Row.mk 41323 40960 30997 30720 26609534977 5000000000 11674574145526291249991841616)
    (Row.mk 30997 30720 124007 122880 26609534977 5000000000 46701932384723730406431928460)
    (Row.mk 124007 122880 20671 20480 26609534977 5000000000 7784261361221018675238458090) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C01
end

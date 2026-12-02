/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2333 4096 70009 122880 32448840203 10000000000 36265059930990055818783615538)
    (Row.mk 70009 122880 17507 30720 32448840203 10000000000 9067194845320800003610131256)
    (Row.mk 17507 30720 23349 40960 32448840203 10000000000 12090832929613672958761923819)
    (Row.mk 23349 40960 35033 61440 16239347471 5000000000 18138109076838328693730839688)
    (Row.mk 35033 61440 14017 24576 16239347471 5000000000 7255987495160650997947714734)
    (Row.mk 14017 24576 2921 5120 16239347471 5000000000 1511819031468081066104568363) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C02
end

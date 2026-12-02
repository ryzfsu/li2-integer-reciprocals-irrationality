/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17983 10240 43163 24576 30627570173 5000000000 12820011989509578608238311296)
    (Row.mk 43163 24576 107917 61440 30627570173 5000000000 32051817456620667221680513609)
    (Row.mk 107917 61440 71951 40960 30627570173 5000000000 21369069957064943693687874474)
    (Row.mk 71951 40960 3373 1920 30629680777 5000000000 1001731012834526214737180004)
    (Row.mk 3373 1920 215891 122880 30629680777 5000000000 64114359763887168927002057289)
    (Row.mk 215891 122880 7197 4096 30629680777 5000000000 2137264489954286627944019619) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C02
end

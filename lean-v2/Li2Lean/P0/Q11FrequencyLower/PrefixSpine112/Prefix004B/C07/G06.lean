/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21127 20480 126781 122880 421705867 78125000 47232547170321693529956560033)
    (Row.mk 126781 122880 1585 1536 421705867 78125000 590452250999523709352228364)
    (Row.mk 1585 1536 42273 40960 421705867 78125000 15746604323419140393268075095)
    (Row.mk 42273 40960 63419 61440 13498387713 2500000000 23621722920606364740845396686)
    (Row.mk 63419 61440 126857 122880 13498387713 2500000000 47247078692832282914389376201)
    (Row.mk 126857 122880 10573 10240 13498387713 2500000000 3937559293760045111891787272) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C07
end

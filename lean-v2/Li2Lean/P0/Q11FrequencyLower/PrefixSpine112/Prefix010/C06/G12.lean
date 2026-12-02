/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17527 10240 210343 122880 7609602229 1250000000 63070142426737787330749116130)
    (Row.mk 210343 122880 105181 61440 7609602229 1250000000 31536859838308509110541818233)
    (Row.mk 105181 61440 70127 40960 7609602229 1250000000 21025765639456976209919691952)
    (Row.mk 70127 40960 1315 768 3805028343 625000000 394255463450005630554464454)
    (Row.mk 1315 768 210419 122880 3805028343 625000000 63084451377508317013206153666)
    (Row.mk 210419 122880 35073 20480 3805028343 625000000 10514671432482426450316815907) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C06
end

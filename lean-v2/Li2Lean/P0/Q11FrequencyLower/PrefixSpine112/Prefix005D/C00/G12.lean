/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12131 10240 145591 122880 58334702133 10000000000 50820325414812692383244233662)
    (Row.mk 145591 122880 14561 12288 58334702133 10000000000 5082394115296849853996275930)
    (Row.mk 14561 12288 48543 40960 58334702133 10000000000 16942518958531323364199433455)
    (Row.mk 48543 40960 9103 7680 14586452761 2500000000 3176948286418276322007495912)
    (Row.mk 9103 7680 145667 122880 14586452761 2500000000 50834788274267164872380798117)
    (Row.mk 145667 122880 24281 20480 14586452761 2500000000 8473067325053585575078093541) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C00
end

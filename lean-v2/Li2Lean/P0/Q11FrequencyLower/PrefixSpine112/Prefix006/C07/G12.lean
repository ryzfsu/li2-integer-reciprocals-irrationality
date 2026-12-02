/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12701 10240 152431 122880 59569576121 10000000000 52121012494863327002190777367)
    (Row.mk 152431 122880 15245 12288 59569576121 10000000000 5212462284910969140046052895)
    (Row.mk 15245 12288 50823 40960 59569576121 10000000000 17376077729653183800709532232)
    (Row.mk 50823 40960 19061 15360 7447375881 1250000000 6516480439301987256837714254)
    (Row.mk 19061 15360 152507 122880 7447375881 1250000000 52135453825481721565256112786)
    (Row.mk 152507 122880 25421 20480 7447375881 1250000000 8689844020360001883456125262) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C07
end

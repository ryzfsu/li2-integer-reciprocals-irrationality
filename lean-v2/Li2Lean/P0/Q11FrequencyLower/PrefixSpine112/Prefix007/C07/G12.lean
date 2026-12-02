/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13917 10240 167023 122880 61447314603 10000000000 54889737853409895396593708108)
    (Row.mk 167023 122880 83521 61440 61447314603 10000000000 27446668986460911875428181311)
    (Row.mk 83521 61440 55687 40960 61447314603 10000000000 18298979360035872463197000590)
    (Row.mk 55687 40960 4177 3072 61452231287 10000000000 1372513454374242529365244541)
    (Row.mk 4177 3072 167099 122880 61452231287 10000000000 54904138257510499323427131885)
    (Row.mk 167099 122880 27853 20480 61452231287 10000000000 9151289721288739234912736192) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C07
end

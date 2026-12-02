/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15133 10240 36323 24576 61673386403 10000000000 11530234557843867985478817973)
    (Row.mk 36323 24576 90817 61440 61673386403 10000000000 28827382055464727686894382587)
    (Row.mk 90817 61440 60551 40960 61673386403 10000000000 19219451807333691629155726214)
    (Row.mk 60551 40960 22709 15360 3854207461 625000000 7207743340304523279276562103)
    (Row.mk 22709 15360 181691 122880 3854207461 625000000 57665538012236776678744240772)
    (Row.mk 181691 122880 6057 4096 3854207461 625000000 1922304309713494432829265592) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C07
end

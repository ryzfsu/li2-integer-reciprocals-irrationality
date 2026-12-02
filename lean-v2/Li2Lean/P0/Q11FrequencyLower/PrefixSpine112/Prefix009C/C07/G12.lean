/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16957 10240 203503 122880 60500575281 10000000000 61781793417949855897245742080)
    (Row.mk 203503 122880 101761 61440 60500575281 10000000000 30892686842659162237708908670)
    (Row.mk 101761 61440 67847 40960 60500575281 10000000000 20596317981347504539804940284)
    (Row.mk 67847 40960 5089 3072 7562892541 1250000000 1544813354853098146939782058)
    (Row.mk 5089 3072 203579 122880 7562892541 1250000000 61796114435564063446465464459)
    (Row.mk 203579 122880 33933 20480 7562892541 1250000000 10299949111394071361803896365) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C07
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18097 10240 217183 122880 30678923067 5000000000 64357437771099237984469947793)
    (Row.mk 217183 122880 108601 61440 30678923067 5000000000 32180506091404415661366328153)
    (Row.mk 108601 61440 72407 40960 30678923067 5000000000 21454862195623654770665236322)
    (Row.mk 72407 40960 5431 3072 38351367 6250000 1609204024582172773924127692)
    (Row.mk 5431 3072 217259 122880 38351367 6250000 64371735372057944976653089990)
    (Row.mk 217259 122880 36213 20480 38351367 6250000 10729218292197556634076492739) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C05
end

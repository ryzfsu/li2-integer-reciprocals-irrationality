/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15437 10240 185263 122880 1217135691 200000000 58340513771284651609946091774)
    (Row.mk 185263 122880 92641 61440 1217135691 200000000 29172051543138991211674110966)
    (Row.mk 92641 61440 61767 40960 1217135691 200000000 19449230797001820978835126780)
    (Row.mk 61767 40960 4633 3072 15211354773 2500000000 1458782042136724689218298268)
    (Row.mk 4633 3072 185339 122880 15211354773 2500000000 58354870969670450267837462152)
    (Row.mk 185339 122880 30893 20480 15211354773 2500000000 9726410040601957418379186235) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C07
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4529 2560 217411 122880 61375239111 10000000000 64400330207162114690542017694)
    (Row.mk 217411 122880 21743 12288 61375239111 10000000000 6440390452718620533876451401)
    (Row.mk 21743 12288 72483 40960 61375239111 10000000000 21469159613192701618813094609)
    (Row.mk 72483 40960 54367 30720 2455183971 400000000 16102763286084770956318921691)
    (Row.mk 54367 30720 217487 122880 2455183971 400000000 64414627441470412542257423402)
    (Row.mk 217487 122880 36251 20480 2455183971 400000000 10736366955162226836620505215) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C06
end

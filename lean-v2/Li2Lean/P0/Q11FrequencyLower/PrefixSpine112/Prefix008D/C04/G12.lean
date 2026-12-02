/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15931 10240 191191 122880 7540644543 1250000000 59459891309407887398439946181)
    (Row.mk 191191 122880 19121 12288 7540644543 1250000000 5946347751105789249279142713)
    (Row.mk 19121 12288 63743 40960 7540644543 1250000000 19822354567670317626766861398)
    (Row.mk 63743 40960 11953 7680 482586827 80000000 3716915617829301424558510222)
    (Row.mk 11953 7680 191267 122880 482586827 80000000 59474236057833256034817675984)
    (Row.mk 191267 122880 31881 20480 482586827 80000000 9912970370117667663724540010) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C04
end

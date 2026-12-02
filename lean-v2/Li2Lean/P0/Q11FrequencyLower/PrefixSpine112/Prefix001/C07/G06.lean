/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13223 20480 79357 122880 37031543063 10000000000 38090114279753893316149906099)
    (Row.mk 79357 122880 4961 7680 37031543063 10000000000 2380863386841127801098537030)
    (Row.mk 4961 7680 5293 8192 37031543063 10000000000 2539834270818634504572669379)
    (Row.mk 5293 8192 39707 61440 37057808429 10000000000 19050606949114528102432148118)
    (Row.mk 39707 61440 79433 122880 37057808429 10000000000 38104913697317401081970065128)
    (Row.mk 79433 122880 6621 10240 37057808429 10000000000 3175717788296274023129693364) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C07
end

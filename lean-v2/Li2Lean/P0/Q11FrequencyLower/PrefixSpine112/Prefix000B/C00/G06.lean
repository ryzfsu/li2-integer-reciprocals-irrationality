/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 10867 20480 65221 122880 29823825537 10000000000 35326359681442140045574287130)
    (Row.mk 65221 122880 1631 3072 29823825537 10000000000 883252258389066128949608454)
    (Row.mk 1631 3072 21753 40960 29823825537 10000000000 11777940314483400628429067558)
    (Row.mk 21753 40960 32639 61440 29856735747 10000000000 17668775752559726376586385818)
    (Row.mk 32639 61440 65297 122880 29856735747 10000000000 35341282020585033923409862230)
    (Row.mk 65297 122880 5443 10240 29856735747 10000000000 2945417707488464599783003341) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C00
end

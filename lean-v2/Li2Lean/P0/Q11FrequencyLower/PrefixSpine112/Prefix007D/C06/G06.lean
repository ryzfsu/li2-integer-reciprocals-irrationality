/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29563 20480 177397 122880 61894328399 10000000000 56853632308194080176333431857)
    (Row.mk 177397 122880 22177 15360 61894328399 10000000000 7107153255224554133233202424)
    (Row.mk 22177 15360 11829 8192 61894328399 10000000000 3790721317620420100684557882)
    (Row.mk 11829 8192 88727 61440 15473393579 2500000000 28432206737862894290571639571)
    (Row.mk 88727 61440 177473 122880 15473393579 2500000000 56868007176056996811997379687)
    (Row.mk 177473 122880 14791 10240 15473393579 2500000000 4739300072108502349868102886) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C06
end

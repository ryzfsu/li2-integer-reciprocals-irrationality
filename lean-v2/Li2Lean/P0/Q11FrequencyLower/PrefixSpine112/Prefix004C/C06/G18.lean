/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 21697 20480 130201 122880 54869322377 10000000000 47886163470213815421918499338)
    (Row.mk 130201 122880 6511 6144 54869322377 10000000000 2394489648419682472121336077)
    (Row.mk 6511 6144 43413 40960 54869322377 10000000000 15964474149336702608948779748)
    (Row.mk 43413 40960 65129 61440 1097676171 200000000 23948525954533705294075456218)
    (Row.mk 65129 61440 130277 122880 1097676171 200000000 47900681351569776438727607173)
    (Row.mk 130277 122880 5429 5120 1097676171 200000000 1996012948980059282953592972) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C06
end

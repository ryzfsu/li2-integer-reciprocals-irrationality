/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6317 10240 75823 122880 35366388527 10000000000 37401277713466305371544930420)
    (Row.mk 75823 122880 37921 61440 35366388527 10000000000 18702492337494173601187434686)
    (Row.mk 37921 61440 25287 40960 35366388527 10000000000 12469563865850774317109779370)
    (Row.mk 25287 40960 1897 3072 35393842149 10000000000 935309962029245320824881448)
    (Row.mk 1897 3072 75899 122880 35393842149 10000000000 37416105325852392351222880485)
    (Row.mk 75899 122880 12653 20480 35393842149 10000000000 6236635355268605383596587329) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C07
end

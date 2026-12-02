/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4213 5120 101131 122880 9185901151 2000000000 42308426654908083563320248709)
    (Row.mk 101131 122880 10115 12288 9185901151 2000000000 4231209041209566981216762572)
    (Row.mk 10115 12288 33723 40960 9185901151 2000000000 14105251380789459958946819577)
    (Row.mk 33723 40960 25297 30720 9190026429 2000000000 10579854461433301020912161663)
    (Row.mk 25297 30720 101207 122880 9190026429 2000000000 42323081522197130287097022913)
    (Row.mk 101207 122880 16871 20480 9190026429 2000000000 7054457528627857311833256811) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C07
end

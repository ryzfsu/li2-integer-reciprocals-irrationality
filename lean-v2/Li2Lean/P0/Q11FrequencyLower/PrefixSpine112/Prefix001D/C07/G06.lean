/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15047 20480 90301 122880 41770222273 10000000000 40215476581911861724314197433)
    (Row.mk 90301 122880 1129 1536 41770222273 10000000000 502739461251643648132608698)
    (Row.mk 1129 1536 30113 40960 41770222273 10000000000 13407612395670663761653400574)
    (Row.mk 30113 40960 45179 61440 10448354351 2500000000 20113258721280980795812583506)
    (Row.mk 45179 61440 90377 122880 10448354351 2500000000 40230197666790001114165860914)
    (Row.mk 90377 122880 7533 10240 10448354351 2500000000 3352823154975392081415860538) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C07
end

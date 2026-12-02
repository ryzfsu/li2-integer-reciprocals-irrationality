/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26599 20480 159613 122880 7579542497 1250000000 53484726631660746626013372763)
    (Row.mk 159613 122880 9977 7680 7579542497 1250000000 3343020734367928586278540821)
    (Row.mk 9977 7680 53217 40960 7579542497 1250000000 17830645618263254766284301800)
    (Row.mk 53217 40960 15967 12288 60643774457 10000000000 5349554194637216096345538977)
    (Row.mk 15967 12288 159689 122880 60643774457 10000000000 53499147024636740220527640177)
    (Row.mk 159689 122880 13309 10240 60643774457 10000000000 4458562674132182848383177336) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C07
end

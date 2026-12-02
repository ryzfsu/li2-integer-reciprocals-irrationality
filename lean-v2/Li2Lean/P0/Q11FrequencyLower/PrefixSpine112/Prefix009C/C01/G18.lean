/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 33477 20480 200881 122880 60395412353 10000000000 61287632935708549186004304264)
    (Row.mk 200881 122880 10045 6144 60395412353 10000000000 3064560720527882688084592698)
    (Row.mk 10045 6144 66973 40960 60395412353 10000000000 20431598625517235206146319977)
    (Row.mk 66973 40960 100469 61440 12079482699 2000000000 30649188666846128436272338734)
    (Row.mk 100469 61440 200957 122880 12079482699 2000000000 61301958781980859273753169346)
    (Row.mk 200957 122880 4187 2560 12079482699 2000000000 1277198754612897170945062852) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C01
end

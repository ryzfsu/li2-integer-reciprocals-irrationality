/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 33819 20480 202933 122880 60475545071 10000000000 61674381369838795678601054268)
    (Row.mk 202933 122880 25369 15360 60475545071 10000000000 7709745237154510205184410823)
    (Row.mk 25369 15360 67657 40960 60475545071 10000000000 20560514138647949199409431146)
    (Row.mk 67657 40960 20299 12288 30238998329 5000000000 6168512292596360670085528606)
    (Row.mk 20299 12288 203009 122880 30238998329 5000000000 61688703427296871746377339611)
    (Row.mk 203009 122880 16919 10240 30238998329 5000000000 5141023659995429598078877810) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C06
end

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

theorem g12 : chainSix packedCoefficients
    (Row.mk 5443 10240 13067 24576 29889595323 10000000000 7069748582592740003941001735)
    (Row.mk 13067 24576 32677 61440 29889595323 10000000000 17676236644953012740815783688)
    (Row.mk 32677 61440 21791 40960 29889595323 10000000000 11785401206901054108244713571)
    (Row.mk 21791 40960 4087 7680 29922404909 10000000000 2209995869085607184023430020)
    (Row.mk 4087 7680 65411 122880 29922404909 10000000000 35363664143920281393257341813)
    (Row.mk 65411 122880 2181 4096 29922404909 10000000000 1178913144545648446165391283) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C00
end

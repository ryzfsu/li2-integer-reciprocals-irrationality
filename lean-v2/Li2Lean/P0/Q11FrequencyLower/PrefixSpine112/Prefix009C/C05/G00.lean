/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8431 5120 202363 122880 3022583779 500000000 61566961499773625190732699998)
    (Row.mk 202363 122880 101191 61440 3022583779 500000000 30785271144280945999804717311)
    (Row.mk 101191 61440 67467 40960 3022583779 500000000 20524707689538359552163208623)
    (Row.mk 67467 40960 10121 6144 15113502227 2500000000 3078885191996735450583536996)
    (Row.mk 10121 6144 202439 122880 15113502227 2500000000 61581284602522306557304264982)
    (Row.mk 202439 122880 33743 20480 15113502227 2500000000 10264144226063232404583665208) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C05
end

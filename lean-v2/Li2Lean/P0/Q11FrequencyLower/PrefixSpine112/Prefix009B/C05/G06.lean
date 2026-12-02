/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6627 4096 198829 122880 60332898741 10000000000 60900781193977147599174604522)
    (Row.mk 198829 122880 3107 1920 60332898741 10000000000 951630681787304253750809779)
    (Row.mk 3107 1920 66289 40960 60332898741 10000000000 20302648688590978076411726016)
    (Row.mk 66289 40960 99443 61440 15083592599 2500000000 30455764244067562961491874824)
    (Row.mk 99443 61440 39781 24576 15083592599 2500000000 12183022180295127859791993488)
    (Row.mk 39781 24576 16577 10240 15083592599 2500000000 5076557775483005496361939508) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C05
end

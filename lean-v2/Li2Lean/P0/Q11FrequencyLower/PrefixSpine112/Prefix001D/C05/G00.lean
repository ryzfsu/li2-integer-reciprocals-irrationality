/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3719 5120 17855 24576 20675114811 5000000000 8003338523945618533835141086)
    (Row.mk 17855 24576 44647 61440 20675114811 5000000000 20010187321561996589664155258)
    (Row.mk 44647 61440 29771 40960 20675114811 5000000000 13341352211570484250139088011)
    (Row.mk 29771 40960 22333 30720 10343421617 2500000000 10006934648624812294061770297)
    (Row.mk 22333 30720 89351 122880 10343421617 2500000000 40031420522496156945414827743)
    (Row.mk 89351 122880 2979 4096 10343421617 2500000000 1334503413957031574763322567) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C05
end

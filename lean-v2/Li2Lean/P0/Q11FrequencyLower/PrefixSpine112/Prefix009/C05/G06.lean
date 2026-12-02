/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32527 20480 195181 122880 7534508303 1250000000 60212783492290428507652442623)
    (Row.mk 195181 122880 305 192 7534508303 1250000000 94088074524121731697502504)
    (Row.mk 305 192 65073 40960 7534508303 1250000000 20073317296415879904366229630)
    (Row.mk 65073 40960 97619 61440 30138159241 5000000000 30111768036860644995699862428)
    (Row.mk 97619 61440 195257 122880 30138159241 5000000000 60227120248860525923749782774)
    (Row.mk 195257 122880 16273 10240 30138159241 5000000000 5019225367888917825958745221) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C05
end

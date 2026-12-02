/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 407 320 156307 122880 60176522483 10000000000 52857230779179192752340836437)
    (Row.mk 156307 122880 78163 61440 60176522483 10000000000 26430419128660082529628365609)
    (Row.mk 78163 61440 10423 8192 60176522483 10000000000 3524296381443854200103538328)
    (Row.mk 10423 8192 39091 30720 3761557161 625000000 13217013293048740549678630301)
    (Row.mk 39091 30720 156383 122880 3761557161 625000000 52871660608934437488245946111)
    (Row.mk 156383 122880 26067 20480 3761557161 625000000 8812544671979843820991095937) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C00
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4043 4096 121309 122880 52464038629 10000000000 46185445774692559016812216861)
    (Row.mk 121309 122880 7583 7680 52464038629 10000000000 2886817777943907042447081413)
    (Row.mk 7583 7680 40449 40960 52464038629 10000000000 15397574366274039844660297047)
    (Row.mk 40449 40960 60683 61440 26240188037 5000000000 23098180864928134300231297990)
    (Row.mk 60683 61440 24277 24576 26240188037 5000000000 9240000068041969465954878319)
    (Row.mk 24277 24576 10117 10240 26240188037 5000000000 3850303244157311800478325396) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C03
end

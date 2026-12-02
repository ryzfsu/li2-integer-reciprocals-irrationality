/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 27131 20480 32561 24576 30512693691 5000000000 10818040332648885655764187455)
    (Row.mk 32561 24576 20353 15360 30512693691 5000000000 6761725572549327818792650758)
    (Row.mk 20353 15360 54281 40960 30512693691 5000000000 18032469161554668213952029314)
    (Row.mk 54281 40960 81431 61440 61031813689 10000000000 27050505188027573990171334494)
    (Row.mk 81431 61440 162881 122880 61031813689 10000000000 54104613254570625298110376933)
    (Row.mk 162881 122880 2715 2048 61031813689 10000000000 901803602003550143883973037) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C06
end

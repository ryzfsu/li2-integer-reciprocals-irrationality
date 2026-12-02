/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 10981 20480 13181 24576 1208621269 400000000 7092126841439388332364914795)
    (Row.mk 13181 24576 16481 30720 1208621269 400000000 8866090801527716471858302245)
    (Row.mk 16481 30720 21981 40960 1208621269 400000000 11822697386438329528550454025)
    (Row.mk 21981 40960 32981 61440 30247870781 10000000000 17735910533411862700071287303)
    (Row.mk 32981 61440 65981 122880 30247870781 10000000000 35475549928651485736924161610)
    (Row.mk 65981 122880 275 512 30247870781 10000000000 147830328103386136532627841) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C01
end

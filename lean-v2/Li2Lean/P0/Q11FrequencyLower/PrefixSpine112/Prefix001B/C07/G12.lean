/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1385 2048 83119 122880 38727511647 10000000000 38821990508351025237383695234)
    (Row.mk 83119 122880 41569 61440 38727511647 10000000000 19412841659758014874445814945)
    (Row.mk 41569 61440 27719 40960 38727511647 10000000000 12943125365281672006742785187)
    (Row.mk 27719 40960 10397 15360 4844080027 1250000000 4854133604668490262323055755)
    (Row.mk 10397 15360 16639 24576 4844080027 1250000000 7767352308806936431532045117)
    (Row.mk 16639 24576 13869 20480 4844080027 1250000000 6473409035985871083266030595) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C07
end

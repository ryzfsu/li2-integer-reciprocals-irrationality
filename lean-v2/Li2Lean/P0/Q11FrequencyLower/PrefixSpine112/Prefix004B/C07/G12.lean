/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10573 10240 25379 24576 5400873889 1000000000 9450868867616392647246662963)
    (Row.mk 25379 24576 63457 61440 5400873889 1000000000 23628988565860502834975308618)
    (Row.mk 63457 61440 42311 40960 5400873889 1000000000 15753869968680708108244183319)
    (Row.mk 42311 40960 15869 15360 27011957531 5000000000 5908155332631221685990728005)
    (Row.mk 15869 15360 126971 122880 27011957531 5000000000 47268875396748406053898356536)
    (Row.mk 126971 122880 4233 4096 27011957531 5000000000 1575750270438082450819756428) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C07
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30817 20480 184921 122880 60931986233 10000000000 58275904343781831740561795026)
    (Row.mk 184921 122880 9247 6144 60931986233 10000000000 2913974692194247603290587874)
    (Row.mk 9247 6144 61653 40960 60931986233 10000000000 19427694444562680582135951763)
    (Row.mk 61653 40960 92489 61440 30459247413 5000000000 29143336406596501857089619326)
    (Row.mk 92489 61440 184997 122880 30459247413 5000000000 58290262282401740426770663748)
    (Row.mk 184997 122880 7709 5120 30459247413 5000000000 2428910489221506411157993508) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C06
end

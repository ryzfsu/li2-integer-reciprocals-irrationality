/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32831 20480 39401 24576 60294740339 10000000000 12111364930240133349727766943)
    (Row.mk 39401 24576 6157 3840 60294740339 10000000000 1892512748920932212345378256)
    (Row.mk 6157 3840 65681 40960 60294740339 10000000000 20187997090186495265283429579)
    (Row.mk 65681 40960 98531 61440 6029565561 1000000000 30283787283235630494107230262)
    (Row.mk 98531 61440 197081 122880 6029565561 1000000000 60571157853206785219620642448)
    (Row.mk 197081 122880 3285 2048 6029565561 1000000000 1009579018846128115799292343) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C01
end

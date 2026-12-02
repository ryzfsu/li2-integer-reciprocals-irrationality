/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23331 20480 28001 24576 57182540237 10000000000 9951322086634088746508005521)
    (Row.mk 28001 24576 17503 15360 57182540237 10000000000 6220028860646327109446915026)
    (Row.mk 17503 15360 46681 40960 57182540237 10000000000 16587950440207683563778673408)
    (Row.mk 46681 40960 70031 61440 2859746011 500000000 24883735869765678288091744531)
    (Row.mk 70031 61440 140081 122880 2859746011 500000000 49771092141899144859186561167)
    (Row.mk 140081 122880 2335 2048 2859746011 500000000 829578542128833746708694937) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C04
end

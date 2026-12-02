/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 24129 20480 144793 122880 14544444969 2500000000 50668450344341513051669004038)
    (Row.mk 144793 122880 36203 30720 14544444969 2500000000 12668016684444185815619152986)
    (Row.mk 36203 30720 48277 40960 14544444969 2500000000 16891894371847192422577620686)
    (Row.mk 48277 40960 14485 12288 29094537427 5000000000 5067929947763936969583562128)
    (Row.mk 14485 12288 144869 122880 29094537427 5000000000 50682915824073474203204786043)
    (Row.mk 144869 122880 6037 5120 29094537427 5000000000 2111938839785301811443307859) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C06
end

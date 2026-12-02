/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3019 2048 181159 122880 15429484323 2500000000 57564977871450788972930967610)
    (Row.mk 181159 122880 90589 61440 15429484323 2500000000 28784284724541221056719392784)
    (Row.mk 90589 61440 60399 40960 15429484323 2500000000 19190720338675914069027352880)
    (Row.mk 60399 40960 5663 3840 61712736619 10000000000 1799242267884021534163654952)
    (Row.mk 5663 3840 36247 24576 61712736619 10000000000 11515868823573456421273011431)
    (Row.mk 36247 24576 30209 20480 61712736619 10000000000 9597155942127586679362416495) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C06
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3549 4096 106489 122880 47813263453 10000000000 43340565015468308775631549403)
    (Row.mk 106489 122880 26627 30720 47813263453 10000000000 10836055362690683833696526904)
    (Row.mk 26627 30720 35509 40960 47813263453 10000000000 14449292620339863273554298646)
    (Row.mk 35509 40960 53273 61440 47832711811 10000000000 21675767123122603742769012565)
    (Row.mk 53273 61440 21313 24576 47832711811 10000000000 8671038121289184280235197027)
    (Row.mk 21313 24576 4441 5120 47832711811 10000000000 1806618622567835935824399898) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C02
end

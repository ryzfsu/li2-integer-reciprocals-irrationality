/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18059 10240 216727 122880 61323292133 10000000000 64271649592513459048194384875)
    (Row.mk 216727 122880 108373 61440 61323292133 10000000000 32137612094072523199643122945)
    (Row.mk 108373 61440 14451 8192 61323292133 10000000000 4285253251739900757977768413)
    (Row.mk 14451 8192 13549 7680 61327594269 10000000000 4017648334773445927813250712)
    (Row.mk 13549 7680 216803 122880 61327594269 10000000000 64285947928976197423357527099)
    (Row.mk 216803 122880 36137 20480 61327594269 10000000000 10714920415650496569196239052) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C04
end

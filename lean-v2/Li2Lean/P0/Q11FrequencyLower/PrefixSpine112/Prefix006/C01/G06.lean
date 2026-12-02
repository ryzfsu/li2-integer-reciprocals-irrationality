/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 24927 20480 149581 122880 59079548133 10000000000 51579294582583109674983021927)
    (Row.mk 149581 122880 935 768 59079548133 10000000000 322393169566672760832898288)
    (Row.mk 935 768 49873 40960 59079548133 10000000000 17195506554632439936170630922)
    (Row.mk 49873 40960 74819 61440 29544849229 5000000000 25795066091137632238679541504)
    (Row.mk 74819 61440 149657 122880 29544849229 5000000000 51593744685804595429616631047)
    (Row.mk 149657 122880 12473 10240 29544849229 5000000000 4299779764540702622382922511) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C01
end

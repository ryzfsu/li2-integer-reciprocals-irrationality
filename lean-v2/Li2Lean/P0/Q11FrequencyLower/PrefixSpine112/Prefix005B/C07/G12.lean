/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11789 10240 141487 122880 28750148057 5000000000 50038956269549326946663498153)
    (Row.mk 141487 122880 70753 61440 28750148057 5000000000 25021287720795113723748773646)
    (Row.mk 70753 61440 9435 8192 28750148057 5000000000 3336412973157460176095131004)
    (Row.mk 9435 8192 17693 15360 28756172727 5000000000 6256226717108485232988026339)
    (Row.mk 17693 15360 141563 122880 28756172727 5000000000 50053432860111693413760278795)
    (Row.mk 141563 122880 23597 20480 28756172727 5000000000 8342841994516144092265150496) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C07
end

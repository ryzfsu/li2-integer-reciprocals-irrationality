/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 14667 20480 88021 122880 40830445857 10000000000 39773608304351099877592733526)
    (Row.mk 88021 122880 2201 3072 40830445857 10000000000 994432311166970845903191987)
    (Row.mk 2201 3072 29353 40960 40830445857 10000000000 13260325518870468057252423436)
    (Row.mk 29353 40960 44039 61440 2553389273 625000000 19892330317078905191974747189)
    (Row.mk 44039 61440 88097 122880 2553389273 625000000 39788344679327048559952237681)
    (Row.mk 88097 122880 7343 10240 2553389273 625000000 3316002391010675948037172051) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C02
end

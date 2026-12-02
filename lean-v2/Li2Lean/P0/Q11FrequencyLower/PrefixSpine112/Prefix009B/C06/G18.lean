/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 33249 20480 199513 122880 30175797747 5000000000 61029743374432529332333466885)
    (Row.mk 199513 122880 49883 30720 30175797747 5000000000 15258331372737071613980339671)
    (Row.mk 49883 30720 66517 40960 30175797747 5000000000 20345635866165422682158339625)
    (Row.mk 66517 40960 19957 12288 15088313431 2500000000 6104048969707805290209640754)
    (Row.mk 19957 12288 199589 122880 15088313431 2500000000 61044071786695219446357289380)
    (Row.mk 199589 122880 8317 5120 15088313431 2500000000 2543652244472889405350476394) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C06
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 20253 20480 121537 122880 52529317667 10000000000 46229108479123922236053389462)
    (Row.mk 121537 122880 30389 30720 52529317667 10000000000 11558186725893011207833039415)
    (Row.mk 30389 30720 8105 8192 52529317667 10000000000 3082425687159225700143172049)
    (Row.mk 8105 8192 60797 61440 52545607947 10000000000 23120011845288907246945511787)
    (Row.mk 60797 61440 121613 122880 52545607947 10000000000 46243662053145200491612778700)
    (Row.mk 121613 122880 1267 1280 52545607947 10000000000 481742712448910527298516219) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C03
end

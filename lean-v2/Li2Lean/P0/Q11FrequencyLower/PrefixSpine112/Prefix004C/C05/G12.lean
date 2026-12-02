/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10801 10240 129631 122880 54723803481 10000000000 47777269871864497644116175955)
    (Row.mk 129631 122880 12965 12288 54723803481 10000000000 4778089992891437858598644827)
    (Row.mk 12965 12288 43223 40960 54723803481 10000000000 15928176655757892065034449494)
    (Row.mk 43223 40960 16211 15360 54738409091 10000000000 5973519998368331217492881002)
    (Row.mk 16211 15360 129707 122880 54738409091 10000000000 47791789987937557173010737115)
    (Row.mk 129707 122880 21621 20480 54738409091 10000000000 7965903328375109188559500693) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C05
end

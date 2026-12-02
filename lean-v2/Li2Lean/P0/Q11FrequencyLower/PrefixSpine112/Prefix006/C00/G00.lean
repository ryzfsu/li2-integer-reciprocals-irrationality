/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 97 80 149011 122880 2948863659 500000000 51470911217025607930251393165)
    (Row.mk 149011 122880 14903 12288 2948863659 500000000 5147452421221123935147616419)
    (Row.mk 14903 12288 49683 40960 2948863659 500000000 17159379064149328509739080465)
    (Row.mk 49683 40960 37267 30720 58987563629 10000000000 12870437539434748448485757533)
    (Row.mk 37267 30720 149087 122880 58987563629 10000000000 51485363108087410579653512243)
    (Row.mk 149087 122880 24851 20480 58987563629 10000000000 8581496007249396904033983796) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C00
end

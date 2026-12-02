/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2179 1280 209203 122880 60805638387 10000000000 62855492512178321342197430448)
    (Row.mk 209203 122880 104611 61440 60805638387 10000000000 31429535126059240141142295879)
    (Row.mk 104611 61440 69747 40960 60805638387 10000000000 20954215994616598604698981349)
    (Row.mk 69747 40960 10463 6144 30404563177 5000000000 3143311285368683471963873938)
    (Row.mk 10463 6144 209279 122880 30404563177 5000000000 62869803422691502337234190632)
    (Row.mk 209279 122880 34883 20480 30404563177 5000000000 10478896854967449227538931363) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C04
end

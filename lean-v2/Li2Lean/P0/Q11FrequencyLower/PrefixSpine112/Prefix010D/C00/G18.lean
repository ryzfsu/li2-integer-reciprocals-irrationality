/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 36441 20480 43733 24576 1921007297 312500000 12927243803127890176792003901)
    (Row.mk 43733 24576 54671 30720 1921007297 312500000 16159948208662838351576540829)
    (Row.mk 54671 30720 72901 40960 1921007297 312500000 21547788882038105372707384895)
    (Row.mk 72901 40960 109361 61440 30738347209 5000000000 32323470225014795490317470897)
    (Row.mk 109361 61440 218741 122880 30738347209 5000000000 64650514246398429675599953925)
    (Row.mk 218741 122880 1823 1024 30738347209 5000000000 538784066960184030044831687) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C00
end

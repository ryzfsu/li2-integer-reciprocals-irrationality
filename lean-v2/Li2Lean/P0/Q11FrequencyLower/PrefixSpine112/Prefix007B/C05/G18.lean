/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 28309 20480 169873 122880 30832390567 5000000000 55429619359543294947292138916)
    (Row.mk 169873 122880 42473 30720 30832390567 5000000000 13858304414220495818110124728)
    (Row.mk 42473 30720 56637 40960 30832390567 5000000000 18478938647417061268253966655)
    (Row.mk 56637 40960 16993 12288 6166851171 1000000000 5544041421565322713467910955)
    (Row.mk 16993 12288 169949 122880 6166851171 1000000000 55444012477090443239850794210)
    (Row.mk 169949 122880 3541 2560 6166851171 1000000000 1155158556803440864278653634) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C05
end

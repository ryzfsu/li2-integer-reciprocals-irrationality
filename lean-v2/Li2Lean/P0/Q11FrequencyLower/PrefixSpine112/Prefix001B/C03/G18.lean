/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2713 4096 81409 122880 37965904613 10000000000 38489493590569397455884057668)
    (Row.mk 81409 122880 20357 30720 37965904613 10000000000 9623297394541120368988297018)
    (Row.mk 20357 30720 27149 40960 37965904613 10000000000 12832295176671005052021778291)
    (Row.mk 27149 40960 40733 61440 9497884117 2500000000 19250290723062646606559597089)
    (Row.mk 40733 61440 16297 24576 9497884117 2500000000 7700855465302321262370050355)
    (Row.mk 16297 24576 849 1280 9497884117 2500000000 401124720533148344446571464) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C03
end

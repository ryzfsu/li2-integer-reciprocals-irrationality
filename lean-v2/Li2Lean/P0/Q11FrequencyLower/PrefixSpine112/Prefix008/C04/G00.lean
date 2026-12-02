/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 375 256 180019 122880 15450748807 2500000000 57349463581589605585436212807)
    (Row.mk 180019 122880 90019 61440 15450748807 2500000000 28676527902040669974470867217)
    (Row.mk 90019 61440 60019 40960 15450748807 2500000000 19118882671921933592128689447)
    (Row.mk 60019 40960 45019 30720 15449879753 2500000000 14340060054161254624835769249)
    (Row.mk 45019 30720 36019 24576 15449879753 2500000000 11472766481344204606937284417)
    (Row.mk 36019 24576 30019 20480 15449879753 2500000000 9561237430999307297459088925) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C04
end

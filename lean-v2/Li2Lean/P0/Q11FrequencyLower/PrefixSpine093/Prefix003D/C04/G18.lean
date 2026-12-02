/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 19721 20480 23669 24576 12899560183 2500000000 9123511262164075561913440208)
    (Row.mk 23669 24576 29591 30720 12899560183 2500000000 11405299567955825537050935590)
    (Row.mk 29591 30720 39461 40960 12899560183 2500000000 15208280070451190148896478617)
    (Row.mk 39461 40960 59201 61440 51615191631 10000000000 22814241064708162184738074082)
    (Row.mk 59201 61440 118421 122880 51615191631 10000000000 45632124026016703909279715850)
    (Row.mk 118421 122880 987 1024 51615191631 10000000000 380298049176332061564759815) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C04
end

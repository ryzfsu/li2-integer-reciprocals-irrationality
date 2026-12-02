/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3551 2048 213079 122880 61058958449 10000000000 63585183419321978651772922627)
    (Row.mk 213079 122880 106549 61440 61058958449 10000000000 31794379756617387190581621882)
    (Row.mk 106549 61440 71039 40960 61058958449 10000000000 21197445199739362982454017187)
    (Row.mk 71039 40960 13321 7680 7632863759 1250000000 3974744479829578750463435579)
    (Row.mk 13321 7680 42631 24576 7632863759 1250000000 12719897549480324982909350296)
    (Row.mk 42631 24576 35529 20480 7632863759 1250000000 10600510634934086786374727081) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C04
end

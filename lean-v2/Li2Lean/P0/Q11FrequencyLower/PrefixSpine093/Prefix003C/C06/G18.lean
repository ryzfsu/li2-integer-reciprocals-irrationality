/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3853 4096 115609 122880 25385343297 5000000000 45092887107891901859439934199)
    (Row.mk 115609 122880 28907 30720 25385343297 5000000000 11274133053874687669131748034)
    (Row.mk 28907 30720 38549 40960 25385343297 5000000000 15033392433624911007390531295)
    (Row.mk 38549 40960 57833 61440 5078820573 1000000000 22551911182012619344163195271)
    (Row.mk 57833 61440 23137 24576 5078820573 1000000000 9021493480991131138384689588)
    (Row.mk 23137 24576 4821 5120 5078820573 1000000000 1879629684319640428150746431) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C06
end

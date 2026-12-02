/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 36251 20480 43505 24576 15345991041 2500000000 12884355202569839797089270687)
    (Row.mk 43505 24576 27193 15360 15345991041 2500000000 8053168785887399485339622398)
    (Row.mk 27193 15360 72521 40960 15345991041 2500000000 21476308184574873623473552554)
    (Row.mk 72521 40960 108791 61440 2455533351 400000000 32216249406363371411559841795)
    (Row.mk 108791 61440 217601 122880 2455533351 400000000 64436073064106830331133255704)
    (Row.mk 217601 122880 3627 2048 2455533351 400000000 1073994121797769195010296793) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C06
end

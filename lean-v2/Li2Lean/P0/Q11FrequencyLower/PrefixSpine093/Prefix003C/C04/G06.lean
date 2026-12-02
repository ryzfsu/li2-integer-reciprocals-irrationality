/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3815 4096 114469 122880 50417808681 10000000000 44874139764090379133067123830)
    (Row.mk 114469 122880 14311 15360 50417808681 10000000000 5609723276935014085279259465)
    (Row.mk 14311 15360 38169 40960 50417808681 10000000000 14960477548104105200488729402)
    (Row.mk 38169 40960 57263 61440 50435565543 10000000000 22442539525296242779687433421)
    (Row.mk 57263 61440 22909 24576 50435565543 10000000000 8977745086865223680845316482)
    (Row.mk 22909 24576 9547 10240 50435565543 10000000000 3741030982959892347059147391) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C04
end

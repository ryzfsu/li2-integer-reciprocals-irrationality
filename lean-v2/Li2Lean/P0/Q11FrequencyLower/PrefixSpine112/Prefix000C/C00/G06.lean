/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2295 4096 68869 122880 3184569217 1000000000 36041814207288979688721879320)
    (Row.mk 68869 122880 8611 15360 3184569217 1000000000 4505692030746042121014601989)
    (Row.mk 8611 15360 22969 40960 3184569217 1000000000 12016419413704471584335897594)
    (Row.mk 22969 40960 34463 61440 15938066147 5000000000 18026490096368848032775817882)
    (Row.mk 34463 61440 13789 24576 15938066147 5000000000 7211340420170931640629088158)
    (Row.mk 13789 24576 5747 10240 15938066147 5000000000 3005035330456481061795215839) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C00
end

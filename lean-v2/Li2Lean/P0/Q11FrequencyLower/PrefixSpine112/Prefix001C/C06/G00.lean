/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1793 2560 86083 122880 20006420593 5000000000 39397653959802392187271620270)
    (Row.mk 86083 122880 43051 61440 20006420593 5000000000 19700670727170283282327532301)
    (Row.mk 43051 61440 28707 40960 20006420593 5000000000 13135009638515799415899420224)
    (Row.mk 28707 40960 4307 6144 8007428163 2000000000 1970435817171612182309641622)
    (Row.mk 4307 6144 86159 122880 8007428163 2000000000 39412403738004455583850388161)
    (Row.mk 86159 122880 14363 20480 8007428163 2000000000 6569348516545563883343164992) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C06
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2097 2560 20135 24576 45764033851 10000000000 8444097677944963991902352767)
    (Row.mk 20135 24576 50347 61440 45764033851 10000000000 21112076397486489414572866696)
    (Row.mk 50347 61440 33571 40960 45764033851 10000000000 14075939057712583077985410195)
    (Row.mk 33571 40960 25183 30720 45784762687 10000000000 10557870381056545289858245828)
    (Row.mk 25183 30720 100751 122880 45784762687 10000000000 42235145848245322092335052558)
    (Row.mk 100751 122880 3359 4096 45784762687 10000000000 1407960338173407234060662238) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C06
end

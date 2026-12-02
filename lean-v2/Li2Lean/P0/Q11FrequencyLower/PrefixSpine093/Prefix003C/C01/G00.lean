/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4707 5120 112987 122880 49951945847 10000000000 44589646601201182744125170529)
    (Row.mk 112987 122880 56503 61440 49951945847 10000000000 22296647414583734362092974840)
    (Row.mk 56503 61440 7535 8192 49951945847 10000000000 2973129535609448917945366283)
    (Row.mk 7535 8192 28261 30720 12492503221 2500000000 11150147804032404982556122224)
    (Row.mk 28261 30720 113063 122880 12492503221 2500000000 44604239375136767377036279153)
    (Row.mk 113063 122880 18847 20480 12492503221 2500000000 7434647918528135733122544387) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C01
end

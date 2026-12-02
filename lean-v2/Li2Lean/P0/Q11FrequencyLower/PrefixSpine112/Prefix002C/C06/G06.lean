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

theorem g06 : chainSix packedCoefficients
    (Row.mk 3359 4096 100789 122880 45805478701 10000000000 42242474415103908440571635196)
    (Row.mk 100789 122880 12601 15360 45805478701 10000000000 5280767332244679543241141547)
    (Row.mk 12601 15360 33609 40960 45805478701 10000000000 14083267624589946080337622628)
    (Row.mk 33609 40960 50423 61440 45826181889 10000000000 21126733531274074567925813986)
    (Row.mk 50423 61440 20173 24576 45826181889 10000000000 8451426244859880309701679582)
    (Row.mk 20173 24576 8407 10240 45826181889 10000000000 3521732946585885458850471876) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C06
end

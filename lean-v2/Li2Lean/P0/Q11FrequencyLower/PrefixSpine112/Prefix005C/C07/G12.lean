/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12093 10240 29027 24576 5824535107 1000000000 10146708606267888594729104832)
    (Row.mk 29027 24576 72577 61440 5824535107 1000000000 25368579571610003793379091074)
    (Row.mk 72577 61440 48391 40960 5824535107 1000000000 16913591746496803627920934766)
    (Row.mk 48391 40960 18149 15360 29128283253 5000000000 6343048915019248756495137824)
    (Row.mk 18149 15360 145211 122880 29128283253 5000000000 50748007385214081313080385820)
    (Row.mk 145211 122880 4841 4096 29128283253 5000000000 1691720781155800664120926876) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C07
end

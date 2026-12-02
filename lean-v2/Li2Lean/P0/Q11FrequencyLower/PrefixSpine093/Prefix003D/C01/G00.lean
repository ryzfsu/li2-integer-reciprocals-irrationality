/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4859 5120 23327 24576 25542108217 5000000000 9057938247884241397599874370)
    (Row.mk 23327 24576 58327 61440 25542108217 5000000000 22646667577115132505251309402)
    (Row.mk 58327 61440 38891 40960 25542108217 5000000000 15098993015698994533005155971)
    (Row.mk 38891 40960 29173 30720 25550761081 5000000000 11325155729506664437303241736)
    (Row.mk 29173 30720 116711 122880 25550761081 5000000000 45304266767024580721369439627)
    (Row.mk 116711 122880 3891 4096 25550761081 5000000000 1510263686469868134702731863) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C01
end

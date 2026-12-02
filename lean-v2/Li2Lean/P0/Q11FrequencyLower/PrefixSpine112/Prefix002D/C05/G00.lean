/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4327 5120 103867 122880 46905257137 10000000000 42835733939115244778355318143)
    (Row.mk 103867 122880 51943 61440 46905257137 10000000000 21419696945673645247515488896)
    (Row.mk 51943 61440 6927 8192 46905257137 10000000000 2856203587843076663331869579)
    (Row.mk 6927 8192 25981 30720 9385055299 2000000000 10711678429504617177225269089)
    (Row.mk 25981 30720 103943 122880 9385055299 2000000000 42850373592470890020014112052)
    (Row.mk 103943 122880 17327 20480 9385055299 2000000000 7142338906835009135845077070) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C05
end

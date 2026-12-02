/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 29677 20480 178081 122880 6188201963 1000000000 56982999744597884047902014582)
    (Row.mk 178081 122880 8905 6144 6188201963 1000000000 2849329654009595012839854578)
    (Row.mk 8905 6144 59373 40960 6188201963 1000000000 18996728801589601612591031504)
    (Row.mk 59373 40960 89069 61440 30940331261 5000000000 28496889859165340800115175957)
    (Row.mk 89069 61440 178157 122880 30940331261 5000000000 56997373020879613821699754618)
    (Row.mk 178157 122880 29 20 30940331261 5000000000 9277501027411732462241931) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C07
end

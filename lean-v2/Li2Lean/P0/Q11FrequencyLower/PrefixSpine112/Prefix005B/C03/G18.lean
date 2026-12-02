/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 23293 20480 139777 122880 11426578797 2000000000 49713163717128691608735984117)
    (Row.mk 139777 122880 34949 30720 11426578797 2000000000 12429196091995953659184706911)
    (Row.mk 34949 30720 9321 8192 11426578797 2000000000 3314693666816518545760573568)
    (Row.mk 9321 8192 69917 61440 57145324467 10000000000 24862012809962103246447728128)
    (Row.mk 69917 61440 139853 122880 57145324467 10000000000 49727646221016722719240901303)
    (Row.mk 139853 122880 1457 1280 57145324467 10000000000 518034029224259884966460163) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C03
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 26713 20480 160297 122880 3036220599 500000000 53614502513371236687950092817)
    (Row.mk 160297 122880 40079 30720 3036220599 500000000 13404526788413431539581810462)
    (Row.mk 40079 30720 10689 8192 3036220599 500000000 3574780785380634592817401495)
    (Row.mk 10689 8192 80177 61440 30365819081 5000000000 26812658197270641068025765596)
    (Row.mk 80177 61440 160373 122880 30365819081 5000000000 53628920995151682409109971238)
    (Row.mk 160373 122880 6683 5120 30365819081 5000000000 2234688565939307729342062307) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C00
end

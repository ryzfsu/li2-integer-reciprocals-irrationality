/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23483 20480 140917 122880 5737909987 1000000000 49930373525584514067968250965)
    (Row.mk 140917 122880 17617 15360 5737909987 1000000000 6241749148418559032015905425)
    (Row.mk 17617 15360 9397 8192 5737909987 1000000000 3329174188849122741471053159)
    (Row.mk 9397 8192 70487 61440 57391276899 10000000000 24970616230876590640168635920)
    (Row.mk 70487 61440 140993 122880 57391276899 10000000000 49944852074401052297205574160)
    (Row.mk 140993 122880 11751 10240 57391276899 10000000000 4162372639223667724253054983) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C06
end

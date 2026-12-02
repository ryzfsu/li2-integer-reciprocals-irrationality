/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2883 5120 69211 122880 32027876159 10000000000 36108804253757303040274734293)
    (Row.mk 69211 122880 6923 12288 32027876159 10000000000 3611252551087786992445219470)
    (Row.mk 6923 12288 23083 40960 32027876159 10000000000 12038748908235326120581912527)
    (Row.mk 23083 40960 17317 30720 16029067341 5000000000 9029991973813752200958636841)
    (Row.mk 17317 30720 69287 122880 16029067341 5000000000 36123689022538336033426267396)
    (Row.mk 69287 122880 11551 20480 16029067341 5000000000 6021235017761554861222792794) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C01
end

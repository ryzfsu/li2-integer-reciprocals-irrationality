/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25573 20480 153457 122880 29868533067 5000000000 52315951096694311322042932940)
    (Row.mk 153457 122880 38369 30720 29868533067 5000000000 13079890169447218867807388926)
    (Row.mk 38369 30720 10233 8192 29868533067 5000000000 3488211349643150434296324158)
    (Row.mk 10233 8192 76757 61440 59746229521 10000000000 26163389898636200270476493777)
    (Row.mk 76757 61440 153533 122880 59746229521 10000000000 52330389335667252815562209891)
    (Row.mk 153533 122880 3199 2560 59746229521 10000000000 1090291642913224120394110024) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C01
end

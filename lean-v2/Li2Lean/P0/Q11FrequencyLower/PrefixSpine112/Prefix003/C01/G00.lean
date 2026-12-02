/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4403 5120 105691 122880 47539691543 10000000000 43186972039944528752814271542)
    (Row.mk 105691 122880 10571 12288 47539691543 10000000000 4319062953256673702800763808)
    (Row.mk 10571 12288 35243 40960 47539691543 10000000000 14398095666627770298333778633)
    (Row.mk 35243 40960 26437 30720 23779656343 5000000000 10799486110475169514402765615)
    (Row.mk 26437 30720 105767 122880 23779656343 5000000000 43201601858625263998524437413)
    (Row.mk 105767 122880 17631 20480 23779656343 5000000000 7200876541677248663379790875) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C01
end

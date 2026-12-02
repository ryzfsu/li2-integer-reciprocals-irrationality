/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8469 5120 40655 24576 60490426957 10000000000 12347765906945405756234054835)
    (Row.mk 40655 24576 101647 61440 60490426957 10000000000 30871204952972088775820961375)
    (Row.mk 101647 61440 67771 40960 60490426957 10000000000 20581996756166329608847574126)
    (Row.mk 67771 40960 50833 30720 60492947171 10000000000 15437392655598242346097301033)
    (Row.mk 50833 30720 203351 122880 60492947171 10000000000 61753150967627625650610533608)
    (Row.mk 203351 122880 6779 4096 60492947171 10000000000 2058557710140148789921765826) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C07
end

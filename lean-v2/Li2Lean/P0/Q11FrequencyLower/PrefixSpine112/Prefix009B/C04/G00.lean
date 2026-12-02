/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 413 256 198259 122880 30159539073 5000000000 60793303777192664415913888959)
    (Row.mk 198259 122880 99139 61440 30159539073 5000000000 30398443244545598385379732424)
    (Row.mk 99139 61440 66099 40960 30159539073 5000000000 20266823063972306391050470946)
    (Row.mk 66099 40960 49579 30720 6032038567 1000000000 15201012971417858847578684283)
    (Row.mk 49579 30720 39667 24576 6032038567 1000000000 12161526914071269761489624836)
    (Row.mk 39667 24576 33059 20480 6032038567 1000000000 10135202874328877071306478276) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C04
end

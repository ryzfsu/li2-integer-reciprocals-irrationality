/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7481 5120 179563 122880 30914103799 5000000000 57263246994317748718691987194)
    (Row.mk 179563 122880 89791 61440 30914103799 5000000000 28633419738397259270935982646)
    (Row.mk 89791 61440 59867 40960 30914103799 5000000000 19090143982805043210369872524)
    (Row.mk 59867 40960 8981 6144 61825300649 10000000000 2863701220459081241022081983)
    (Row.mk 8981 6144 179639 122880 61825300649 10000000000 57277616859096046425225948469)
    (Row.mk 179639 122880 29943 20480 61825300649 10000000000 9546868216360072707051366580) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C03
end

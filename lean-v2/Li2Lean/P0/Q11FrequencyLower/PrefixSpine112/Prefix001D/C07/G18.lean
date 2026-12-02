/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3017 4096 90529 122880 20931458163 5000000000 40259638334055548683223183195)
    (Row.mk 90529 122880 22637 30720 20931458163 5000000000 10065829569193151488993213456)
    (Row.mk 22637 30720 30189 40960 20931458163 5000000000 13422332729417846360128606596)
    (Row.mk 30189 40960 45293 61440 20943026917 5000000000 20135339034253455536913776911)
    (Row.mk 45293 61440 18121 24576 20943026917 5000000000 8054871583508256350277898659)
    (Row.mk 18121 24576 59 80 20943026917 5000000000 26222680817295057114204573) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C07
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26979 20480 161893 122880 30460011481 5000000000 53917246441586594093989794903)
    (Row.mk 161893 122880 20239 15360 30460011481 5000000000 6740106247506974775084920230)
    (Row.mk 20239 15360 53977 40960 30460011481 5000000000 17974817835173281341827995086)
    (Row.mk 53977 40960 16195 12288 30463373587 5000000000 5392805701798133862055559568)
    (Row.mk 16195 12288 161969 122880 30463373587 5000000000 53931660517442888331866374609)
    (Row.mk 161969 122880 13499 10240 30463373587 5000000000 4494605333658924899954245245) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C04
end

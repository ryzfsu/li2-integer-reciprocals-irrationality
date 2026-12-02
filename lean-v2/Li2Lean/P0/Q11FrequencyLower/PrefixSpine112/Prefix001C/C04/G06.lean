/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 14211 20480 17057 24576 9917753227 2500000000 7848549793308719404200099096)
    (Row.mk 17057 24576 10663 15360 9917753227 2500000000 4905804733686844975443128384)
    (Row.mk 10663 15360 28441 40960 9917753227 2500000000 13083375579572783009856708914)
    (Row.mk 28441 40960 42671 61440 7939106171 2000000000 19626907787111936662192309621)
    (Row.mk 42671 61440 85361 122880 7939106171 2000000000 39257504376020837652484297535)
    (Row.mk 85361 122880 1423 2048 7939106171 2000000000 654353219068645721989222051) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C04
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14781 20480 17741 24576 41114852513 10000000000 7981243416650498102572537720)
    (Row.mk 17741 24576 22181 30720 41114852513 10000000000 9977475016249938112263343983)
    (Row.mk 22181 30720 29581 40960 41114852513 10000000000 13304527671557898262636640225)
    (Row.mk 29581 40960 44381 61440 20569228293 5000000000 19958632966141597611635949949)
    (Row.mk 44381 61440 88781 122880 20569228293 5000000000 39920948817837128095646403407)
    (Row.mk 88781 122880 185 256 20569228293 5000000000 83176315981967425820470762) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C03
end

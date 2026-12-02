/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17717 10240 212623 122880 61027565953 10000000000 63499354783087283241636880625)
    (Row.mk 212623 122880 106321 61440 61027565953 10000000000 31751465533854857733385738488)
    (Row.mk 106321 61440 70887 40960 61027565953 10000000000 21168835781456823795474494705)
    (Row.mk 70887 40960 5317 3072 30515734187 5000000000 1587752090326772399388542393)
    (Row.mk 5317 3072 212699 122880 30515734187 5000000000 63513659873812333903155055743)
    (Row.mk 212699 122880 35453 20480 30515734187 5000000000 10586206021099354922076744289) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C03
end

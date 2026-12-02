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

theorem g18 : chainSix packedCoefficients
    (Row.mk 29981 20480 35981 24576 7726215747 1250000000 11465582003914537217030936806)
    (Row.mk 35981 24576 44981 30720 7726215747 1250000000 14332875576737682393022991662)
    (Row.mk 44981 30720 59981 40960 7726215747 1250000000 19111698194503102038524771186)
    (Row.mk 59981 40960 89981 61440 965724957 156250000 28669343424625224619422368952)
    (Row.mk 89981 61440 179981 122880 965724957 156250000 57342279104176191949454889020)
    (Row.mk 179981 122880 375 256 965724957 156250000 119470565308934514040480014) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C03
end

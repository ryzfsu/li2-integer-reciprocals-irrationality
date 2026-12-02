/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21887 20480 131341 122880 27578385879 5000000000 48103900647606381294052390375)
    (Row.mk 131341 122880 821 768 27578385879 5000000000 300672056496305255945437029)
    (Row.mk 821 768 43793 40960 27578385879 5000000000 16037052470966280338172151828)
    (Row.mk 43793 40960 65699 61440 13792754589 2500000000 24057392884040262177168957245)
    (Row.mk 65699 61440 131417 122880 13792754589 2500000000 48118414104958032570811131569)
    (Row.mk 131417 122880 10953 10240 13792754589 2500000000 4010170201961292166169879219) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C01
end

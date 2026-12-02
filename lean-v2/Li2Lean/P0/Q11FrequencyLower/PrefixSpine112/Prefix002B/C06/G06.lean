/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 16187 20480 97141 122880 2778345247 625000000 41538430192110140373808307517)
    (Row.mk 97141 122880 2429 3072 2778345247 625000000 1038552494006436079428648972)
    (Row.mk 2429 3072 32393 40960 2778345247 625000000 13848589766655113802247316739)
    (Row.mk 32393 40960 48599 61440 44475061021 10000000000 20774719405620685074037758993)
    (Row.mk 48599 61440 97217 122880 44475061021 10000000000 41553108294093061766591915578)
    (Row.mk 97217 122880 8103 10240 44475061021 10000000000 3463064812377328825746237597) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C06
end

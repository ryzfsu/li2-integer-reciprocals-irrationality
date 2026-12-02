/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3589 2048 215359 122880 12244311849 2000000000 64014258445550293455516062259)
    (Row.mk 215359 122880 107689 61440 12244311849 2000000000 32008916798695802725775662678)
    (Row.mk 107689 61440 71799 40960 12244311849 2000000000 21340469580487270019343929722)
    (Row.mk 71799 40960 26927 15360 30612869197 5000000000 8003122984720276135856398212)
    (Row.mk 26927 15360 43087 24576 30612869197 5000000000 12805711801258820811263883032)
    (Row.mk 43087 24576 35909 20480 30612869197 5000000000 10672022354509799365207680689) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C01
end

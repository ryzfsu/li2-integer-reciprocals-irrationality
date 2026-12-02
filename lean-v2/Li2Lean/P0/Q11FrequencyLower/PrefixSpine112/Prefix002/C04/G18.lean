/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3093 4096 92809 122880 21388646893 5000000000 40701010812996696575681543449)
    (Row.mk 92809 122880 23207 30720 21388646893 5000000000 10176171766907966734365587149)
    (Row.mk 23207 30720 30949 40960 21388646893 5000000000 13569454430678677743538332025)
    (Row.mk 30949 40960 46433 61440 42799863041 10000000000 20356019743108692436026580744)
    (Row.mk 46433 61440 18577 24576 42799863041 10000000000 8143143130036821650741748659)
    (Row.mk 18577 24576 3871 5120 42799863041 10000000000 1696641324331016114331587924) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C04
end

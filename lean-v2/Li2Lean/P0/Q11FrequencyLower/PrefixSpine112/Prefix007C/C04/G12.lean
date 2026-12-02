/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14411 10240 172951 122880 30913723469 5000000000 56012389038527942150772123980)
    (Row.mk 172951 122880 17297 12288 30913723469 5000000000 5601598542678221297244625531)
    (Row.mk 17297 12288 57663 40960 30913723469 5000000000 18673193934478900045299243716)
    (Row.mk 57663 40960 10813 7680 7728707931 1250000000 3501448635530852347877494913)
    (Row.mk 10813 7680 173027 122880 7728707931 1250000000 56026774521955258606999595396)
    (Row.mk 173027 122880 28841 20480 7728707931 1250000000 9338395143970632670384660627) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C04
end

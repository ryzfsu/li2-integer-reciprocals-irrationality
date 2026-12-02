/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6987 5120 167707 122880 30752419021 5000000000 55019334407650087856283947534)
    (Row.mk 167707 122880 83863 61440 30752419021 5000000000 27511467042472120918301343057)
    (Row.mk 83863 61440 11183 8192 30752419021 5000000000 3668435583333276784055391512)
    (Row.mk 11183 8192 41941 30720 30754742363 5000000000 13757533350704304857982515646)
    (Row.mk 41941 30720 167783 122880 30754742363 5000000000 55033733043400846016308465244)
    (Row.mk 167783 122880 27967 20480 30754742363 5000000000 9172888778625405340672407912) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C01
end

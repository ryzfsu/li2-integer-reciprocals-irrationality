/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21811 20480 26177 24576 3440147937 625000000 9603362747963132488998062610)
    (Row.mk 26177 24576 16363 15360 3440147937 625000000 6002555321545415680792284977)
    (Row.mk 16363 15360 43641 40960 3440147937 625000000 16008023795499572509830321198)
    (Row.mk 43641 40960 65471 61440 55056709547 10000000000 24013850091113006102639883271)
    (Row.mk 65471 61440 130961 122880 55056709547 10000000000 48031328959549381702123085677)
    (Row.mk 130961 122880 2183 2048 55056709547 10000000000 800582628641216616108778312) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C00
end

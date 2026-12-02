/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10839 10240 130087 122880 54840314149 10000000000 47864386091067438212214257009)
    (Row.mk 130087 122880 65053 61440 54840314149 10000000000 23934007850358109609368320478)
    (Row.mk 65053 61440 8675 8192 54840314149 10000000000 3191443019451751811365211849)
    (Row.mk 8675 8192 4067 3840 6856853029 1250000000 1496102339507869996707317102)
    (Row.mk 4067 3840 130163 122880 6856853029 1250000000 47878904418147133914754117785)
    (Row.mk 130163 122880 21697 20480 6856853029 1250000000 7980422325577730741875406700) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C06
end

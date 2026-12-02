/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15589 10240 187087 122880 60588595847 10000000000 58685041467484366494396407589)
    (Row.mk 187087 122880 93553 61440 60588595847 10000000000 29344314902763870630644562387)
    (Row.mk 93553 61440 12475 8192 60588595847 10000000000 3912814542232333395137984436)
    (Row.mk 12475 8192 23393 15360 3786403501 625000000 7336975806419749414371286679)
    (Row.mk 23393 15360 187163 122880 3786403501 625000000 58699394759148573790702964050)
    (Row.mk 187163 122880 31197 20480 3786403501 625000000 9783830509476430877100557512) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C03
end

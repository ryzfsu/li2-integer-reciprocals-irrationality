/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15389 20480 92353 122880 21298118501 5000000000 40612771611105674335253673838)
    (Row.mk 92353 122880 23093 30720 21298118501 5000000000 10154112148437414370647257659)
    (Row.mk 23093 30720 30797 40960 21298118501 5000000000 13540041848655059779366467717)
    (Row.mk 30797 40960 9241 12288 10654729521 2500000000 4062380246776050234828403532)
    (Row.mk 9241 12288 92429 122880 10654729521 2500000000 40627479359143885900182202696)
    (Row.mk 92429 122880 963 1280 10654729521 2500000000 423241210626287357529368464) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C03
end

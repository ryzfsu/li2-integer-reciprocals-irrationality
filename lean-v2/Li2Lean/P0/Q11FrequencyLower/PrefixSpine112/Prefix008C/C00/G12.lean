/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3095 2048 185719 122880 15193249093 2500000000 58426654501579209043467987185)
    (Row.mk 185719 122880 92869 61440 15193249093 2500000000 29215121785357019814913993587)
    (Row.mk 92869 61440 61919 40960 15193249093 2500000000 19477944209876118714595523414)
    (Row.mk 61919 40960 11611 7680 15190883591 2500000000 3652338854895252608085494055)
    (Row.mk 11611 7680 37159 24576 15190883591 2500000000 11688202143360595812527140263)
    (Row.mk 37159 24576 30969 20480 15190883591 2500000000 9740766624177841725306698121) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C00
end

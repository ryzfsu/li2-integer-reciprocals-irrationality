/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15969 10240 191647 122880 30155890691 5000000000 59545957476197295350401878128)
    (Row.mk 191647 122880 95833 61440 30155890691 5000000000 29774771722801965467967089181)
    (Row.mk 95833 61440 12779 8192 30155890691 5000000000 3970208627023707037454215935)
    (Row.mk 12779 8192 23963 15360 15077568531 2500000000 7444589419431757903489426681)
    (Row.mk 23963 15360 191723 122880 15077568531 2500000000 59560301295901047509418505211)
    (Row.mk 191723 122880 31957 20480 15077568531 2500000000 9927314537783050259488739205) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C05
end

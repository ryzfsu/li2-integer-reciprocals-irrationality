/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18999 20480 114013 122880 2513766249 500000000 44786618149151623970914876219)
    (Row.mk 114013 122880 7127 7680 2513766249 500000000 2799391571473508726042354628)
    (Row.mk 7127 7680 38017 40960 2513766249 500000000 14931304038436877493825404656)
    (Row.mk 38017 40960 11407 12288 25146588567 5000000000 4479755906436064415329869156)
    (Row.mk 11407 12288 114089 122880 25146588567 5000000000 44801205990731714381263948724)
    (Row.mk 114089 122880 9509 10240 25146588567 5000000000 3733737741202448423033158625) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C03
end

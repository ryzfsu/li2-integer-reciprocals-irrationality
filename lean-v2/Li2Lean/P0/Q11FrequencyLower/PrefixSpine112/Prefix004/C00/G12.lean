/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10003 10240 24011 24576 6512704027 1250000000 9189049480579485562045748673)
    (Row.mk 24011 24576 60037 61440 6512704027 1250000000 22974443725879515078809132485)
    (Row.mk 60037 61440 40031 40960 6512704027 1250000000 15317509159868037095741861032)
    (Row.mk 40031 40960 7507 7680 1042364581 200000000 2872260467902354070951665308)
    (Row.mk 7507 7680 120131 122880 1042364581 200000000 45959807472264684026900528854)
    (Row.mk 120131 122880 4005 4096 1042364581 200000000 1532114914569671955909670876) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C00
end

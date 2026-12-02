/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15817 10240 189823 122880 60380876949 10000000000 59201659192798021010583686116)
    (Row.mk 189823 122880 94921 61440 60380876949 10000000000 29602623048633031337129135411)
    (Row.mk 94921 61440 63287 40960 60380876949 10000000000 19736277663969907311558550358)
    (Row.mk 63287 40960 4747 3072 7547254757 1250000000 1480310496918269604466324019)
    (Row.mk 4747 3072 189899 122880 7547254757 1250000000 59216006751731034355534524815)
    (Row.mk 189899 122880 31653 20480 7547254757 1250000000 9869932269485376162887884413) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C01
end

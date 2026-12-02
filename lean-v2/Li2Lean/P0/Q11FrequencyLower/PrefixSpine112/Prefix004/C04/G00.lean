/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1267 1280 121651 122880 1051237729 200000000 46250938716433310447299663537)
    (Row.mk 121651 122880 12167 12288 1051237729 200000000 4625457701716376397937785652)
    (Row.mk 12167 12288 40563 40960 1051237729 200000000 15419405099097211222309964396)
    (Row.mk 40563 40960 30427 30720 52578153149 10000000000 11565463389205445100706689799)
    (Row.mk 30427 30720 121727 122880 52578153149 10000000000 46265491795759063523406583879)
    (Row.mk 121727 122880 20291 20480 52578153149 10000000000 7711521669018056801518040135) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C04
end

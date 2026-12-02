/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8963 5120 215131 122880 7650612021 1250000000 63971356016833912481318341803)
    (Row.mk 215131 122880 21515 12288 7650612021 1250000000 6397493126203016145839255232)
    (Row.mk 21515 12288 71723 40960 7650612021 1250000000 21326168833146552791067020652)
    (Row.mk 71723 40960 53797 30720 61209053879 10000000000 15995520432265927141792513799)
    (Row.mk 53797 30720 215207 122880 61209053879 10000000000 63985656950903617087137177293)
    (Row.mk 215207 122880 35871 20480 61209053879 10000000000 10664872027493448114239236453) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C01
end

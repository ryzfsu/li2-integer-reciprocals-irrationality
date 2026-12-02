/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3245 4096 97369 122880 22269796353 5000000000 41582463134533445526800721029)
    (Row.mk 97369 122880 24347 30720 22269796353 5000000000 10396533090476152824697652144)
    (Row.mk 24347 30720 32469 40960 22269796353 5000000000 13863267186975538091911506645)
    (Row.mk 32469 40960 48713 61440 11140269199 2500000000 20796735365803478492604962714)
    (Row.mk 48713 61440 19489 24576 11140269199 2500000000 8319427974790627849948627849)
    (Row.mk 19489 24576 4061 5120 11140269199 2500000000 1733367041165527424502222003) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C06
end

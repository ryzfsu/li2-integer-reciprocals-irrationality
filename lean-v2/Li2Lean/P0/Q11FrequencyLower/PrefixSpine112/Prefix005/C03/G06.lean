/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 22647 20480 135901 122880 56258314101 10000000000 48974198736864178388320486412)
    (Row.mk 135901 122880 1699 1536 56258314101 10000000000 612222785620855274529185226)
    (Row.mk 1699 1536 45313 40960 56258314101 10000000000 16327148981706384208965664562)
    (Row.mk 45313 40960 67979 61440 56271590283 10000000000 24492535511610111005926573643)
    (Row.mk 67979 61440 135977 122880 56271590283 10000000000 48988695083975480588872096288)
    (Row.mk 135977 122880 11333 10240 56271590283 10000000000 4082693260615731472657278437) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C03
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32071 20480 38489 24576 60293806371 10000000000 11939311979665659330466661520)
    (Row.mk 38489 24576 12029 7680 60293806371 10000000000 3731259091482705929426810106)
    (Row.mk 12029 7680 64161 40960 60293806371 10000000000 19901243673178738651215668966)
    (Row.mk 64161 40960 96251 61440 6029277039 1000000000 29853658282884393087635934857)
    (Row.mk 96251 61440 192521 122880 6029277039 1000000000 59710902102422731390935721834)
    (Row.mk 192521 122880 3209 2048 6029277039 1000000000 995241460491662950612451973) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C07
end

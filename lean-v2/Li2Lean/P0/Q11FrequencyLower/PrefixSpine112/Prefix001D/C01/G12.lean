/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1461 2048 87679 122880 635741189 156250000 39707288192599013952833743623)
    (Row.mk 87679 122880 43849 61440 635741189 156250000 19855486459791253690688737761)
    (Row.mk 43849 61440 29239 40960 635741189 156250000 13238219204669420272300348114)
    (Row.mk 29239 40960 10967 15360 40711308587 10000000000 4964792784485666932822639871)
    (Row.mk 10967 15360 17551 24576 40711308587 10000000000 7944405381044557815891168981)
    (Row.mk 17551 24576 14629 20480 40711308587 10000000000 6620951917004945998015897228) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C01
end

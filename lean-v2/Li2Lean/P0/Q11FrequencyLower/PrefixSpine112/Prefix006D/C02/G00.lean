/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3351 2560 160867 122880 2431835257 400000000 53722635979041975718991211446)
    (Row.mk 160867 122880 80443 61440 2431835257 400000000 26863120111840435463552337473)
    (Row.mk 80443 61440 10727 8192 2431835257 400000000 3581989630344851440443860282)
    (Row.mk 10727 8192 40231 30720 3800183187 625000000 13433362168380080826493864774)
    (Row.mk 40231 30720 160943 122880 3800183187 625000000 53737052878726170853972768085)
    (Row.mk 160943 122880 26827 20480 3800183187 625000000 8956776178465493060067306566) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C02
end

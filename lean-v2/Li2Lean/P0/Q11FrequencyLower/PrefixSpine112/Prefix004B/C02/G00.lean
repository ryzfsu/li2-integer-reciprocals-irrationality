/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2591 2560 124387 122880 13332318761 2500000000 46774644239904150192023739013)
    (Row.mk 124387 122880 62203 61440 13332318761 2500000000 23389139811581225756962268319)
    (Row.mk 62203 61440 8295 8192 13332318761 2500000000 3118794332433494331359248768)
    (Row.mk 8295 8192 31111 30720 53344971419 10000000000 11696387582482170921750661448)
    (Row.mk 31111 30720 124463 122880 53344971419 10000000000 46789185653445899320909113819)
    (Row.mk 124463 122880 20747 20480 53344971419 10000000000 7798803492843117010232941967) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C02
end

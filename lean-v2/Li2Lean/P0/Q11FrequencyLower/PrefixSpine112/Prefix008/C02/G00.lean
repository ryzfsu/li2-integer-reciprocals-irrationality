/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3731 2560 179107 122880 61849094007 10000000000 57177024152707165075495468081)
    (Row.mk 179107 122880 89563 61440 61849094007 10000000000 28590308448172973108947088023)
    (Row.mk 89563 61440 11943 8192 61849094007 10000000000 3812280641938625638116647296)
    (Row.mk 11943 8192 44791 30720 30923353507 5000000000 14296950587727383867378459853)
    (Row.mk 44791 30720 179183 122880 30923353507 5000000000 57191395061838453720943604838)
    (Row.mk 179183 122880 29867 20480 30923353507 5000000000 9532497960311365602211565900) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C02
end

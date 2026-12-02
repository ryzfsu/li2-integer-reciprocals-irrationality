/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 137 160 21047 24576 47382276587 10000000000 8619836921714020125356617834)
    (Row.mk 21047 24576 52627 61440 47382276587 10000000000 21551421355230818993840438077)
    (Row.mk 52627 61440 35091 40960 47382276587 10000000000 14368833595630869052996803330)
    (Row.mk 35091 40960 26323 30720 23700998421 5000000000 10777539709467372361574138740)
    (Row.mk 26323 30720 105311 122880 23700998421 5000000000 43113816863398763910431714148)
    (Row.mk 105311 122880 3511 4096 23700998421 5000000000 1437249162116230245615542932) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C00
end

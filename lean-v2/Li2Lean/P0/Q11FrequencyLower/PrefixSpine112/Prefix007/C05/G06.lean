/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 27663 20480 165997 122880 61355082193 10000000000 54695313027983041459053795333)
    (Row.mk 165997 122880 1297 960 61355082193 10000000000 427335264193164923176394357)
    (Row.mk 1297 960 11069 8192 61355082193 10000000000 3646834306200609253173262154)
    (Row.mk 11069 8192 83027 61440 6136038909 1000000000 27353057678418793665107990525)
    (Row.mk 83027 61440 166073 122880 6136038909 1000000000 54709716108212915086400439822)
    (Row.mk 166073 122880 13841 10240 6136038909 1000000000 4559443070594798394351218400) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C05
end

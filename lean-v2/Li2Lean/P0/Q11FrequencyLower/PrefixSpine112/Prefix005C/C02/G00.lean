/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2971 2560 142627 122880 28869421509 5000000000 50256077915745030579884985137)
    (Row.mk 142627 122880 71323 61440 28869421509 5000000000 25129848058922025302947781576)
    (Row.mk 71323 61440 9511 8192 28869421509 5000000000 3350887620258918917546556813)
    (Row.mk 9511 8192 35671 30720 14437658757 2500000000 12566733118466924466898431965)
    (Row.mk 35671 30720 142703 122880 14437658757 2500000000 50270550627799259721126161669)
    (Row.mk 142703 122880 23787 20480 14437658757 2500000000 8379028127613655852076680905) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C02
end

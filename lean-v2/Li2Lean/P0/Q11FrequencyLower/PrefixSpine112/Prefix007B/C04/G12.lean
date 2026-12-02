/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14107 10240 169303 122880 61626088487 10000000000 55321664861985961866546038734)
    (Row.mk 169303 122880 84661 61440 61626088487 10000000000 27662631759748028098873703924)
    (Row.mk 84661 61440 56447 40960 61626088487 10000000000 18442954054988819691210489124)
    (Row.mk 56447 40960 2117 1536 15407517521 2500000000 691655759979993994534331605)
    (Row.mk 2117 1536 169379 122880 15407517521 2500000000 55336059419797586114722674068)
    (Row.mk 169379 122880 28233 20480 15407517521 2500000000 9223276338193834426746350358) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C04
end

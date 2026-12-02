/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12083 20480 72517 122880 8434374229 2500000000 36755662738919971667357852151)
    (Row.mk 72517 122880 9067 15360 8434374229 2500000000 4594922082470143416750942045)
    (Row.mk 9067 15360 4837 8192 8434374229 2500000000 2450872702637021550688827579)
    (Row.mk 4837 8192 36287 61440 8441555579 2500000000 18383402189157469067987942437)
    (Row.mk 36287 61440 72593 122880 8441555579 2500000000 36770518176052425487921511467)
    (Row.mk 72593 122880 6051 10240 8441555579 2500000000 3064519327731684473603218821) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C00
end

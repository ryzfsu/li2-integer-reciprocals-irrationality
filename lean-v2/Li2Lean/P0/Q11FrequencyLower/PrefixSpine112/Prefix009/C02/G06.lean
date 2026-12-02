/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32299 20480 193813 122880 60277212311 10000000000 59954696217504489719313208919)
    (Row.mk 193813 122880 24229 15360 60277212311 10000000000 7494785137172177402789103390)
    (Row.mk 24229 15360 64617 40960 60277212311 10000000000 19987288655930499788934543679)
    (Row.mk 64617 40960 19387 12288 60276873951 10000000000 5996545082874842656707491188)
    (Row.mk 19387 12288 193889 122880 60276873951 10000000000 59969035680249896827304601820)
    (Row.mk 193889 122880 16159 10240 60276873951 10000000000 4997718376858133811807043341) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C02
end

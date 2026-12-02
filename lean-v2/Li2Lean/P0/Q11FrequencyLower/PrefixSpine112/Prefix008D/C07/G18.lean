/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 32109 20480 192673 122880 60289851419 10000000000 59739586051030757278104000277)
    (Row.mk 192673 122880 48173 30720 60289851419 10000000000 14935792875388667953145629053)
    (Row.mk 48173 30720 64237 40960 60289851419 10000000000 19915585647505732287608159885)
    (Row.mk 64237 40960 19273 12288 30144470297 5000000000 5975034237392005368076687039)
    (Row.mk 19273 12288 192749 122880 30144470297 5000000000 59753927795764963100634919528)
    (Row.mk 192749 122880 251 160 30144470297 5000000000 77809261989653184295664290) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C07
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 33363 20480 200197 122880 12074494641 2000000000 61158693930551798935990029499)
    (Row.mk 200197 122880 25027 15360 12074494641 2000000000 7645284465652451515348869443)
    (Row.mk 25027 15360 13349 8192 12074494641 2000000000 4077723834065083423527913489)
    (Row.mk 13349 8192 100127 61440 30187153819 5000000000 30584719643911641005892123751)
    (Row.mk 100127 61440 200273 122880 30187153819 5000000000 61173021055762269114282027777)
    (Row.mk 200273 122880 16691 10240 30187153819 5000000000 5098050234566231442075056944) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C00
end

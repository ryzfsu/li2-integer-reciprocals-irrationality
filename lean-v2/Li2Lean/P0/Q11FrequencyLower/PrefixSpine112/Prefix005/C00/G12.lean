/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11219 10240 134647 122880 27981569837 5000000000 48734968729132153783045260229)
    (Row.mk 134647 122880 67333 61440 27981569837 5000000000 24369296997921315397885868561)
    (Row.mk 67333 61440 8979 8192 27981569837 5000000000 3249481282996186951267122591)
    (Row.mk 8979 8192 8419 7680 5597668497 1000000000 3046615279777287703746872842)
    (Row.mk 8419 7680 134723 122880 5597668497 1000000000 48749469690327955637991508895)
    (Row.mk 134723 122880 22457 20480 5597668497 1000000000 8125515814436798014194776288) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C00
end

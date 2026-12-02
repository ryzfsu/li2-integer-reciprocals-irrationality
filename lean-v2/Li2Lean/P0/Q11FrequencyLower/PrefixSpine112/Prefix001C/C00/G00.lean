/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 217 320 83347 122880 38827927377 10000000000 38866301945338330056231931980)
    (Row.mk 83347 122880 41683 61440 38827927377 10000000000 19434997169563087793515481419)
    (Row.mk 41683 61440 5559 8192 38827927377 10000000000 2591579113213133614513181360)
    (Row.mk 5559 8192 20851 30720 38852990331 10000000000 9719344755640176910172073514)
    (Row.mk 20851 30720 83423 122880 38852990331 10000000000 38881071312227173698055903489)
    (Row.mk 83423 122880 13907 20480 38852990331 10000000000 6480793927867714397227871182) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C00
end

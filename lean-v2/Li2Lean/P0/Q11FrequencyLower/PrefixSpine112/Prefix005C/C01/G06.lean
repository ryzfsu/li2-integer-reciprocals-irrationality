/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23711 20480 28457 24576 57667819583 10000000000 10038189505573045661198139250)
    (Row.mk 28457 24576 4447 3840 57667819583 10000000000 1568580188113298950198697443)
    (Row.mk 4447 3840 47441 40960 57667819583 10000000000 16732728165088007723949784464)
    (Row.mk 47441 40960 71171 61440 28839844541 5000000000 25100901477392042365168535443)
    (Row.mk 71171 61440 142361 122880 28839844541 5000000000 50205421398189236189144183106)
    (Row.mk 142361 122880 2373 2048 28839844541 5000000000 836817330424716027257029623) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C01
end

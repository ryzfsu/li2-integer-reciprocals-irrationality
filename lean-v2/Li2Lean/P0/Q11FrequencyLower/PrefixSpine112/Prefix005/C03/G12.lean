/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11333 10240 27203 24576 56284854197 10000000000 9799188630692792283507772063)
    (Row.mk 27203 24576 68017 61440 56284854197 10000000000 24499783581102439412807349253)
    (Row.mk 68017 61440 45351 40960 56284854197 10000000000 16334397051205125246497450598)
    (Row.mk 45351 40960 17009 15360 28149052909 5000000000 6125851890962412105822493284)
    (Row.mk 17009 15360 136091 122880 28149052909 5000000000 49010439084460485678757212432)
    (Row.mk 136091 122880 4537 4096 28149052909 5000000000 1633802100796759487093875153) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C03
end

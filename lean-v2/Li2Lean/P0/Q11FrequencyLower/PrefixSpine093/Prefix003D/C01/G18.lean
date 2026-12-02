/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 19493 20480 116977 122880 25593936571 5000000000 45355278353121730329021768546)
    (Row.mk 116977 122880 29249 30720 25593936571 5000000000 11339730468444349750415169534)
    (Row.mk 29249 30720 7801 8192 25593936571 5000000000 3024171024839051549025150980)
    (Row.mk 7801 8192 58517 61440 51205107811 10000000000 22683104424776058449512500057)
    (Row.mk 58517 61440 117053 122880 51205107811 10000000000 45369852304681692139022995330)
    (Row.mk 117053 122880 2439 2560 51205107811 10000000000 945281161207911653751518396) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C01
end

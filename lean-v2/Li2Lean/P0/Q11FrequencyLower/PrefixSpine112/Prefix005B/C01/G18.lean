/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 23141 20480 27773 24576 7116536847 1250000000 9907870578715052185336265780)
    (Row.mk 27773 24576 34721 30720 7116536847 1250000000 12385743586272313451902596156)
    (Row.mk 34721 30720 46301 40960 7116536847 1250000000 16515531926612285063667912518)
    (Row.mk 46301 40960 69461 61440 28472463181 5000000000 24775108598910870625008154975)
    (Row.mk 69461 61440 138941 122880 28472463181 5000000000 49553838599047587066163526934)
    (Row.mk 138941 122880 579 512 28472463181 5000000000 206489416597991944290552518) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C01
end

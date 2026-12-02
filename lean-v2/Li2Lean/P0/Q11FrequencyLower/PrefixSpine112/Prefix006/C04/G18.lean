/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25193 20480 151177 122880 59358396479 10000000000 51882697133302525762668696450)
    (Row.mk 151177 122880 37799 30720 59358396479 10000000000 12971577111093441412305413520)
    (Row.mk 37799 30720 10081 8192 59358396479 10000000000 3459327982723281246866459145)
    (Row.mk 10081 8192 75617 61440 59368147999 10000000000 25946765511365966054028040399)
    (Row.mk 75617 61440 151253 122880 59368147999 10000000000 51897142290024952187991662826)
    (Row.mk 151253 122880 6303 5120 59368147999 10000000000 2162531397613805183593113660) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C04
end

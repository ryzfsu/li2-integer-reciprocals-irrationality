/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25383 20480 152317 122880 29775335057 5000000000 52099350066890943653851187723)
    (Row.mk 152317 122880 9521 7680 29775335057 5000000000 3256435031723699595700998781)
    (Row.mk 9521 7680 10157 8192 29775335057 5000000000 3473771395590198337408335314)
    (Row.mk 10157 8192 76187 61440 59560130481 10000000000 26055090672857642169979567823)
    (Row.mk 76187 61440 152393 122880 59560130481 10000000000 52113791743169116621870503235)
    (Row.mk 152393 122880 12701 10240 59560130481 10000000000 4343116843851455526590229073) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C07
end

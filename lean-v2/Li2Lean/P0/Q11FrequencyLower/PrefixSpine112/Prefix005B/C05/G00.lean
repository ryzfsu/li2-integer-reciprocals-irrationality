/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5847 5120 140347 122880 28628315223 5000000000 49821776040313080175019501967)
    (Row.mk 140347 122880 70183 61440 28628315223 5000000000 24912698097502809691300969126)
    (Row.mk 70183 61440 9359 8192 28628315223 5000000000 3321934422214350761841607075)
    (Row.mk 9359 8192 35101 30720 57268934513 10000000000 12458159113736399639064127219)
    (Row.mk 35101 30720 140423 122880 57268934513 10000000000 49836256560200221954552012224)
    (Row.mk 140423 122880 23407 20480 57268934513 10000000000 8306646108163786958140454259) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C05
end

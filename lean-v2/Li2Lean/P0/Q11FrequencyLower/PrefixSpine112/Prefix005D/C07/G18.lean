/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 24813 20480 148897 122880 2358266017 400000000 51449232931808865746865931664)
    (Row.mk 148897 122880 37229 30720 2358266017 400000000 12863211504188488202969421110)
    (Row.mk 37229 30720 9929 8192 2358266017 400000000 3430430605782083453774381235)
    (Row.mk 9929 8192 74477 61440 1474174219 250000000 25730036070871957723581868977)
    (Row.mk 74477 61440 148973 122880 1474174219 250000000 51463685181795095551192094900)
    (Row.mk 148973 122880 97 80 1474174219 250000000 33507355603442671248881706) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C07
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4879 4096 146389 122880 29244504109 5000000000 50972173083677618109648620909)
    (Row.mk 146389 122880 18301 15360 29244504109 5000000000 6371973521550233980582759111)
    (Row.mk 18301 15360 48809 40960 29244504109 5000000000 16993134415244721188509900319)
    (Row.mk 48809 40960 73223 61440 58499929329 10000000000 25491509151838883742164008827)
    (Row.mk 73223 61440 29293 24576 58499929329 10000000000 10197326669247191374120825193)
    (Row.mk 29293 24576 12207 10240 58499929329 10000000000 4249187364451000337643309135) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C02
end

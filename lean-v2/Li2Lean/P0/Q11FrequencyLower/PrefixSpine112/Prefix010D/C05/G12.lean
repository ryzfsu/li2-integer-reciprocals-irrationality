/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18401 10240 220831 122880 61644735187 10000000000 65043586059473226952515244049)
    (Row.mk 220831 122880 22085 12288 61644735187 10000000000 6504715902590319175004281981)
    (Row.mk 22085 12288 73623 40960 61644735187 10000000000 21683577328308386329387244085)
    (Row.mk 73623 40960 27611 15360 61649354277 10000000000 8131788117067543658609823235)
    (Row.mk 27611 15360 220907 122880 61649354277 10000000000 65057877880749982923530124207)
    (Row.mk 220907 122880 36821 20480 61649354277 10000000000 10843575136259213335476490036) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C05
end

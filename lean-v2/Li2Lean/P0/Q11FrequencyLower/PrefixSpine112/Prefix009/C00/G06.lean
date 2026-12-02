/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32147 20480 192901 122880 60286391299 10000000000 59782610826644494492437585678)
    (Row.mk 192901 122880 4823 3072 60286391299 10000000000 1494654904063631150267204169)
    (Row.mk 4823 3072 64313 40960 60286391299 10000000000 19929927162968411842373801108)
    (Row.mk 64313 40960 96479 61440 60285601837 10000000000 29896683402863089644787576074)
    (Row.mk 96479 61440 192977 122880 60285601837 10000000000 59796952113009793129709170422)
    (Row.mk 192977 122880 16083 10240 60285601837 10000000000 4983378117563149371927717613) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C00
end

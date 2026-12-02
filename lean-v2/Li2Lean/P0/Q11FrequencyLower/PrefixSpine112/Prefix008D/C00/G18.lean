/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 31577 20480 189481 122880 30199480213 5000000000 59137093230365917289154464428)
    (Row.mk 189481 122880 9475 6144 30199480213 5000000000 2957034015598932144409217181)
    (Row.mk 9475 6144 63173 40960 30199480213 5000000000 19714755794578258052894472517)
    (Row.mk 63173 40960 94769 61440 60395818597 10000000000 29573927222818052192599486700)
    (Row.mk 94769 61440 189557 122880 60395818597 10000000000 59151441497684426412358717175)
    (Row.mk 189557 122880 7899 5120 60395818597 10000000000 2464792855828397193541964171) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C00
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4119 4096 123589 122880 6638535847 1250000000 46621940095083244086831931865)
    (Row.mk 123589 122880 15451 15360 6638535847 1250000000 5828197039890501819676421558)
    (Row.mk 15451 15360 41209 40960 6638535847 1250000000 15543070841016700674651807218)
    (Row.mk 41209 40960 61823 61440 10624829667 2000000000 23316424353433105911726657518)
    (Row.mk 61823 61440 24733 24576 10624829667 2000000000 9327296974115409559880086041)
    (Row.mk 24733 24576 10307 10240 10624829667 2000000000 3886676751182276025200062433) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C00
end

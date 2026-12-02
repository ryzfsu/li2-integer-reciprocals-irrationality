/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 20177 20480 121081 122880 5239857099 1000000000 46141780090144318000704779914)
    (Row.mk 121081 122880 6055 6144 5239857099 1000000000 2307270950561017423563061050)
    (Row.mk 6055 6144 40373 40960 5239857099 1000000000 15383019303849080455936122361)
    (Row.mk 40373 40960 60569 61440 13103738899 2500000000 23076348395564952287697069781)
    (Row.mk 60569 61440 121157 122880 13103738899 2500000000 46156335649973244403378472552)
    (Row.mk 121157 122880 5049 5120 13103738899 2500000000 1923332270336756899419851322) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C02
end

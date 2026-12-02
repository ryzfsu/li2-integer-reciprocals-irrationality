/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11751 10240 141031 122880 2296137647 400000000 49952091250605619932689853894)
    (Row.mk 141031 122880 14105 12288 2296137647 400000000 4995571081416943044590899515)
    (Row.mk 14105 12288 47023 40960 2296137647 400000000 16653110120459666535904467318)
    (Row.mk 47023 40960 4409 3840 57415592719 10000000000 1561342184132433804649645654)
    (Row.mk 4409 3840 141107 122880 57415592719 10000000000 49966569406749630153877237929)
    (Row.mk 141107 122880 23521 20480 57415592719 10000000000 8328364817486299510361485274) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C06
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 32717 20480 196321 122880 7535658181 1250000000 60427819210181360545235768068)
    (Row.mk 196321 122880 9817 6144 7535658181 1250000000 3021570142800060973012869414)
    (Row.mk 9817 6144 65453 40960 7535658181 1250000000 20144995497527552083610717765)
    (Row.mk 65453 40960 98189 61440 30142973129 5000000000 30219285059963657131149013365)
    (Row.mk 98189 61440 196397 122880 30142973129 5000000000 60442153738036836446020681426)
    (Row.mk 196397 122880 1023 640 30142973129 5000000000 314821548681837840414129147) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C07
end

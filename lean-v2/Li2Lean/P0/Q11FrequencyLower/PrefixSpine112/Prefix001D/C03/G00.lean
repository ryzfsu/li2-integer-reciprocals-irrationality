/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3681 5120 88363 122880 2048645849 500000000 39839917917123441141923003393)
    (Row.mk 88363 122880 44191 61440 2048645849 500000000 19921800738856186992142879362)
    (Row.mk 44191 61440 29467 40960 2048645849 500000000 13282428335355871156722522683)
    (Row.mk 29467 40960 4421 6144 40996610019 10000000000 1992548425109904896557623989)
    (Row.mk 4421 6144 88439 122880 40996610019 10000000000 39854651966112762316205118549)
    (Row.mk 88439 122880 14743 20480 40996610019 10000000000 6643055899636756365550988549) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C03
end

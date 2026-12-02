/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 28651 20480 34385 24576 61782375069 10000000000 11163633356992778302428585654)
    (Row.mk 34385 24576 21493 15360 61782375069 10000000000 6977720475367504197742931638)
    (Row.mk 21493 15360 57321 40960 61782375069 10000000000 18608453603064964084972766241)
    (Row.mk 57321 40960 85991 61440 61785130173 10000000000 27914478901865366552120262830)
    (Row.mk 85991 61440 172001 122880 61785130173 10000000000 55832554786549821111867609507)
    (Row.mk 172001 122880 2867 2048 61785130173 10000000000 930602529294240344478943772) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C02
end

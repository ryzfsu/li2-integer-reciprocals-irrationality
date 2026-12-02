/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 731 512 175459 122880 61893588291 10000000000 56487012826365559485579697387)
    (Row.mk 175459 122880 87739 61440 61893588291 10000000000 28245303851273794674397985091)
    (Row.mk 87739 61440 58499 40960 61893588291 10000000000 18831400855806587605504279405)
    (Row.mk 58499 40960 43879 30720 61894289701 10000000000 14124449355246059693295451984)
    (Row.mk 43879 30720 35107 24576 61894289701 10000000000 11300278452648635109407123679)
    (Row.mk 35107 24576 29259 20480 61894289701 10000000000 9417497849033121818378248926) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C02
end

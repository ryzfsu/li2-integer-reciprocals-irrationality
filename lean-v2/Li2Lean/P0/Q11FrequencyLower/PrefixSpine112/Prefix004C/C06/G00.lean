/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 541 512 129859 122880 54782154339 10000000000 47820829323820957052703409856)
    (Row.mk 129859 122880 64939 61440 54782154339 10000000000 23912229578432330231378551771)
    (Row.mk 64939 61440 43299 40960 54782154339 10000000000 15942696323756268340389374102)
    (Row.mk 43299 40960 32479 30720 13699178049 2500000000 11957929691759408559696918190)
    (Row.mk 32479 30720 25987 24576 13699178049 2500000000 9567069708835078063335254872)
    (Row.mk 25987 24576 21659 20480 13699178049 2500000000 7973163050447719024436197722) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C06
end

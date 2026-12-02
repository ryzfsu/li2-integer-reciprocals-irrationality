/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 20443 20480 122677 122880 1321322091 250000000 46447377593659647042997564075)
    (Row.mk 122677 122880 15337 15360 1321322091 250000000 5806376848596012726920548213)
    (Row.mk 15337 15360 8181 8192 1321322091 250000000 3096976797568949945113531564)
    (Row.mk 8181 8192 61367 61440 13217234537 2500000000 23229144558981433433026139837)
    (Row.mk 61367 61440 122753 122880 13217234537 2500000000 46461926252058731099687475143)
    (Row.mk 122753 122880 10231 10240 13217234537 2500000000 3872130280485551380978069477) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C06
end

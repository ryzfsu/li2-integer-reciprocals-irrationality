/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18287 10240 219463 122880 7691885353 1250000000 64786312928843480402327594039)
    (Row.mk 219463 122880 109741 61440 7691885353 1250000000 32394943215937324976008688924)
    (Row.mk 109741 61440 73167 40960 7691885353 1250000000 21597819975803074112741818318)
    (Row.mk 73167 40960 343 192 1923112633 312500000 101245364711638184143484052)
    (Row.mk 343 192 219539 122880 1923112633 312500000 64800606895993536507519309165)
    (Row.mk 219539 122880 36593 20480 1923112633 312500000 10800696728174293007311908278) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C02
end

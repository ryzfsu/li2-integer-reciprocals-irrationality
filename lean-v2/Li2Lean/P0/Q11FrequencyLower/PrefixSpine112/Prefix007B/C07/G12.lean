/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14221 10240 170671 122880 30857327671 5000000000 55580737568725979329093161366)
    (Row.mk 170671 122880 17069 12288 30857327671 5000000000 5558433536534580692528421314)
    (Row.mk 17069 12288 56903 40960 30857327671 5000000000 18529311050031168755862049966)
    (Row.mk 56903 40960 21341 15360 3085901041 500000000 6948941365371422798113475550)
    (Row.mk 21341 15360 170747 122880 3085901041 500000000 55595128683981739701885376311)
    (Row.mk 170747 122880 28461 20480 3085901041 500000000 9266454405521147006513810443) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C07
end

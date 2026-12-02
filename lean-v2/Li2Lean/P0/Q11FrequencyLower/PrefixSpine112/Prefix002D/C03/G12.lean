/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8597 10240 103183 122880 2916502917 625000000 42703958331006260330617868083)
    (Row.mk 103183 122880 51601 61440 2916502917 625000000 21353809610639296825145031936)
    (Row.mk 51601 61440 34407 40960 2916502917 625000000 14237093361792316053526170239)
    (Row.mk 34407 40960 2581 3072 145888177 31250000 1067873523082701338685956898)
    (Row.mk 2581 3072 103259 122880 145888177 31250000 42718601735078637141885796659)
    (Row.mk 103259 122880 17213 20480 145888177 31250000 7120377086782570653508173926) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C03
end

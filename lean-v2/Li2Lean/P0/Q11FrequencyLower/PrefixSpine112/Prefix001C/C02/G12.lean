/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7039 10240 84487 122880 9831525639 2500000000 39087784460115681199170195997)
    (Row.mk 84487 122880 42253 61440 9831525639 2500000000 19545737394129987856610983837)
    (Row.mk 42253 61440 5635 8192 9831525639 2500000000 2606344338818266978203932699)
    (Row.mk 5635 8192 1321 1920 39350842269 10000000000 610919614721366126551490644)
    (Row.mk 1321 1920 84563 122880 39350842269 10000000000 39102545567949918275082863986)
    (Row.mk 84563 122880 14097 20480 39350842269 10000000000 6517705959938519957993045523) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C02
end

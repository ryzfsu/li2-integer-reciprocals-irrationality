/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 35 32 134419 122880 55908836643 10000000000 48691464153570953376528541421)
    (Row.mk 134419 122880 67219 61440 55908836643 10000000000 24347544815955986155144340786)
    (Row.mk 67219 61440 44819 40960 55908836643 10000000000 16232905030865148734285973808)
    (Row.mk 44819 40960 33619 30720 11184486131 2000000000 12175585133906329600193549197)
    (Row.mk 33619 30720 26899 24576 11184486131 2000000000 9741193192201106211456025323)
    (Row.mk 26899 24576 22419 20480 11184486131 2000000000 8118265228123337522130230367) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C00
end

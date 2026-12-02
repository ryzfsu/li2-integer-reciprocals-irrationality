/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7177 5120 172267 122880 12359693909 2000000000 55882911317024989314648915587)
    (Row.mk 172267 122880 86143 61440 12359693909 2000000000 27943254062182090550873064632)
    (Row.mk 86143 61440 11487 8192 12359693909 2000000000 3726006994668185300812036569)
    (Row.mk 11487 8192 43081 30720 61801049391 10000000000 13973425426000759876761091320)
    (Row.mk 43081 30720 172343 122880 61801049391 10000000000 55897298476307215459715587230)
    (Row.mk 172343 122880 28727 20480 61801049391 10000000000 9316815872822926859341970200) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C03
end

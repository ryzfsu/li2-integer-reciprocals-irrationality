/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7609 10240 91327 122880 42185537783 10000000000 40414169131815367401794199400)
    (Row.mk 91327 122880 45673 61440 42185537783 10000000000 20208923884975688347479940858)
    (Row.mk 45673 61440 6091 8192 42185537783 10000000000 2694768425147211257783226354)
    (Row.mk 6091 8192 11423 15360 42208475123 10000000000 5053150619199271718181877562)
    (Row.mk 11423 15360 91403 122880 42208475123 10000000000 40428883499117818020564481727)
    (Row.mk 91403 122880 15237 20480 42208475123 10000000000 6738760335631254207373855197) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C01
end

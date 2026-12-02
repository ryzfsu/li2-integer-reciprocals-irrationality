/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 24623 20480 147757 122880 7343421697 1250000000 51232420324278111504117364778)
    (Row.mk 147757 122880 2309 1920 7343421697 1250000000 800563036142095712565654647)
    (Row.mk 2309 1920 9853 8192 7343421697 1250000000 3415976552450102147606462819)
    (Row.mk 9853 8192 73907 61440 58757968371 10000000000 25621631122626769276988278878)
    (Row.mk 73907 61440 147833 122880 58757968371 10000000000 51246876188603350925867167422)
    (Row.mk 147833 122880 12321 10240 58757968371 10000000000 4270874176400347892831729936) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C05
end

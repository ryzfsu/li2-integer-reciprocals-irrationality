/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 26029 20480 156193 122880 12031938139 2000000000 52835585620305213964108165637)
    (Row.mk 156193 122880 39053 30720 12031938139 2000000000 13209798295331378573339042198)
    (Row.mk 39053 30720 52077 40960 12031938139 2000000000 17614266909508506701378498832)
    (Row.mk 52077 40960 15625 12288 15042028627 2500000000 5284640826190806171357269390)
    (Row.mk 15625 12288 156269 122880 15042028627 2500000000 52850015781475968655167307569)
    (Row.mk 156269 122880 407 320 15042028627 2500000000 137639643977166848122569570) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C07
end

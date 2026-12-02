/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2259 2048 135559 122880 28089199673 5000000000 48908961734539285163521456432)
    (Row.mk 135559 122880 67789 61440 28089199673 5000000000 24456293080183356392145953967)
    (Row.mk 67789 61440 45199 40960 28089199673 5000000000 16305403522923699868315661684)
    (Row.mk 45199 40960 2119 1920 56191749127 10000000000 764372421246192471536581912)
    (Row.mk 2119 1920 27127 24576 56191749127 10000000000 9784691866665247978232136161)
    (Row.mk 27127 24576 22609 20480 56191749127 10000000000 8154513948247455827394743726) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C02
end

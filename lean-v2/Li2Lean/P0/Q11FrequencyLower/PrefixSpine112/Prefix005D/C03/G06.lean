/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 24471 20480 29369 24576 29287999477 5000000000 10211786194299039274304248845)
    (Row.mk 29369 24576 9179 7680 29287999477 5000000000 3191409105732133766836858376)
    (Row.mk 9179 7680 48961 40960 29287999477 5000000000 17022053465539814599816356684)
    (Row.mk 48961 40960 73451 61440 2343472477 400000000 25534887543107179323851542503)
    (Row.mk 73451 61440 146921 122880 2343472477 400000000 51073389760502135565839991176)
    (Row.mk 146921 122880 2449 2048 2343472477 400000000 851283406991433739526212140) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C03
end

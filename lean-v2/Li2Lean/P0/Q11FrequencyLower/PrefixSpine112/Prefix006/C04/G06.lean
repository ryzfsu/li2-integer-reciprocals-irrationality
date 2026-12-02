/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5031 4096 150949 122880 14829811583 2500000000 51839360260865923281709784254)
    (Row.mk 150949 122880 18871 15360 14829811583 2500000000 6480371468415574893764817684)
    (Row.mk 18871 15360 50329 40960 14829811583 2500000000 17282194406383618249379950818)
    (Row.mk 50329 40960 75503 61440 741613193 125000000 25925097338173873804766702432)
    (Row.mk 75503 61440 30205 24576 741613193 125000000 10370761223783666880776813790)
    (Row.mk 30205 24576 12587 10240 741613193 125000000 4321451462238805911409286190) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C04
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 35947 20480 215701 122880 12249342709 2000000000 64078609990775859636247710083)
    (Row.mk 215701 122880 5393 3072 12249342709 2000000000 1602054625073404413275281964)
    (Row.mk 5393 3072 71913 40960 12249342709 2000000000 21361920002449591266686713481)
    (Row.mk 71913 40960 107879 61440 30625462173 5000000000 32044667502007473991768473171)
    (Row.mk 107879 61440 215777 122880 30625462173 5000000000 64092909992935995329499808187)
    (Row.mk 215777 122880 17983 10240 30625462173 5000000000 5341373747842767649500443421) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C02
end

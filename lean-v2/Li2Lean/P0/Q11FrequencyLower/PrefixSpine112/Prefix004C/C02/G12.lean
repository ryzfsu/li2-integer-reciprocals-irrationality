/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10687 10240 128263 122880 54369694123 10000000000 47515856367708155814693651805)
    (Row.mk 128263 122880 64141 61440 54369694123 10000000000 23759743890879666499589897827)
    (Row.mk 64141 61440 42767 40960 54369694123 10000000000 15841039725603255790849128920)
    (Row.mk 42767 40960 401 384 54384585521 10000000000 148521095477699419769992996)
    (Row.mk 401 384 128339 122880 54384585521 10000000000 47530381909925827898524214284)
    (Row.mk 128339 122880 21393 20480 54384585521 10000000000 7922335541333360128907757552) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C02
end

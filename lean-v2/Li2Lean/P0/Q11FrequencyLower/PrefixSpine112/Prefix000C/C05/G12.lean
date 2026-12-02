/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5937 10240 71263 122880 33099380937 10000000000 36510452580611968196832078154)
    (Row.mk 71263 122880 35641 61440 33099380937 10000000000 18257084619159098428798296003)
    (Row.mk 35641 61440 23767 40960 33099380937 10000000000 12172628618048306151863937932)
    (Row.mk 23767 40960 1783 3072 16564324077 5000000000 913040060702622964439331107)
    (Row.mk 1783 3072 71339 122880 16564324077 5000000000 36525318960210977462393652703)
    (Row.mk 71339 122880 11893 20480 16564324077 5000000000 6088172575079311667311681629) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C05
end

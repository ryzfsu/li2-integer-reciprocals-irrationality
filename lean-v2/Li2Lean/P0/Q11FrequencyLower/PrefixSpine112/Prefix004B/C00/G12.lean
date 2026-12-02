/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10307 10240 123703 122880 13284999523 2500000000 46643757137701706190769024736)
    (Row.mk 123703 122880 61861 61440 13284999523 2500000000 23323696620562464415566325266)
    (Row.mk 61861 61440 41247 40960 13284999523 2500000000 15550343108153892699677745227)
    (Row.mk 41247 40960 1547 1536 53155836057 10000000000 583183317346458129744098542)
    (Row.mk 1547 1536 123779 122880 53155836057 10000000000 46658301430894540567790174271)
    (Row.mk 123779 122880 20633 20480 53155836057 10000000000 7776989575666673678285142362) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C00
end

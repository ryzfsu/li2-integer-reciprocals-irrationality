/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13347 10240 160183 122880 60709907107 10000000000 53592874393766210956309354621)
    (Row.mk 160183 122880 80101 61440 60709907107 10000000000 26798239556732466877529774201)
    (Row.mk 80101 61440 53407 40960 60709907107 10000000000 17866694606640313686946182495)
    (Row.mk 53407 40960 2003 1536 15179292073 2500000000 670046106414211306081917654)
    (Row.mk 2003 1536 160259 122880 15179292073 2500000000 53607293193115494916715039550)
    (Row.mk 160259 122880 26713 20480 15179292073 2500000000 8935149643309897084614939462) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C00
end

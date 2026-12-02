/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13993 10240 33587 24576 15380821817 2500000000 11012505945583581928956528934)
    (Row.mk 33587 24576 83977 61440 15380821817 2500000000 27533064629249757005678314359)
    (Row.mk 83977 61440 55991 40960 15380821817 2500000000 18356576258956884663928539594)
    (Row.mk 55991 40960 20999 15360 61527842081 10000000000 6884166035379215470557891330)
    (Row.mk 20999 15360 168011 122880 61527842081 10000000000 55076927776991116873785644706)
    (Row.mk 168011 122880 5601 4096 61527842081 10000000000 1836017575291507541012168956) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C01
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13233 10240 31763 24576 3783154021 625000000 10666659919905443720517285946)
    (Row.mk 31763 24576 79417 61440 3783154021 625000000 26668452639884990392294383017)
    (Row.mk 79417 61440 52951 40960 3783154021 625000000 17780170315525246896130977202)
    (Row.mk 52951 40960 19859 15360 60538137103 10000000000 6668014574993402879900987409)
    (Row.mk 19859 15360 158891 122880 60538137103 10000000000 53347722239887151815459657910)
    (Row.mk 158891 122880 5297 4096 60538137103 10000000000 1778377595546608341635014027) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C05
end

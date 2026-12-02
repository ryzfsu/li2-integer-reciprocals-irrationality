/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14021 20480 16829 24576 9794332023 2500000000 7804270541240713838373347757)
    (Row.mk 16829 24576 21041 30720 9794332023 2500000000 9756260912587365750516915299)
    (Row.mk 21041 30720 28061 40960 9794332023 2500000000 13009578186730165889272561191)
    (Row.mk 28061 40960 42101 61440 19601081979 5000000000 19516212717868202400646473522)
    (Row.mk 42101 61440 84221 122880 19601081979 5000000000 39036116276996912243756229478)
    (Row.mk 84221 122880 351 512 19601081979 5000000000 162665862849923933614270521) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C01
end

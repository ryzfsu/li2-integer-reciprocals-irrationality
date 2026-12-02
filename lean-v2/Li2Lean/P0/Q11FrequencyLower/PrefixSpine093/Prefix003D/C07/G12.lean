/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1993 2048 119599 122880 51968432963 10000000000 45857879912250035751564576224)
    (Row.mk 119599 122880 59809 61440 51968432963 10000000000 22930760233505264068949218466)
    (Row.mk 59809 61440 39879 40960 51968432963 10000000000 15288387000211386615192218399)
    (Row.mk 39879 40960 14957 15360 51985124157 10000000000 5733600189140745458920873118)
    (Row.mk 14957 15360 23935 24576 51985124157 10000000000 9174488400898194157036865266)
    (Row.mk 23935 24576 19949 20480 51985124157 10000000000 7646013745789035121793232549) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C07
end

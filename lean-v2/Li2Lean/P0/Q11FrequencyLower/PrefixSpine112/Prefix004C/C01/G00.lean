/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1063 1024 127579 122880 54190070771 10000000000 47385112770517276475739572647)
    (Row.mk 127579 122880 63799 61440 54190070771 10000000000 23694372435753675263138394058)
    (Row.mk 63799 61440 42539 40960 54190070771 10000000000 15797458984446327167144662614)
    (Row.mk 42539 40960 31909 30720 2168204187 400000000 11849002254004143472018435392)
    (Row.mk 31909 30720 25531 24576 2168204187 400000000 9479928211908906159967071378)
    (Row.mk 25531 24576 21279 20480 2168204187 400000000 7900545513987875662946459004) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C01
end

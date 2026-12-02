/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 21089 20480 126553 122880 53917433047 10000000000 47188950744127994077122152006)
    (Row.mk 126553 122880 31643 30720 53917433047 10000000000 11798145971563234745772857703)
    (Row.mk 31643 30720 42197 40960 53917433047 10000000000 15732072336326514702000663965)
    (Row.mk 42197 40960 12661 12288 1348317007 250000000 4719985011231228890176036099)
    (Row.mk 12661 12288 126629 122880 1348317007 250000000 47203483196255651423286685077)
    (Row.mk 126629 122880 5277 5120 1348317007 250000000 1966963177533921180044708451) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C06
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8811 5120 211483 122880 60950856383 10000000000 63284763084823860369696989385)
    (Row.mk 211483 122880 105751 61440 60950856383 10000000000 31644169924809898753195341798)
    (Row.mk 105751 61440 70507 40960 60950856383 10000000000 21097305535457598889397929202)
    (Row.mk 70507 40960 10577 6144 15238657481 2500000000 3164774667754211067354778871)
    (Row.mk 10577 6144 211559 122880 15238657481 2500000000 63299070095755434723840700636)
    (Row.mk 211559 122880 35263 20480 15238657481 2500000000 10550441138064633278003139686) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C01
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13043 10240 31307 24576 30104997707 5000000000 10580103921294540358815252897)
    (Row.mk 31307 24576 78277 61440 30104997707 5000000000 26452063459580050355797162523)
    (Row.mk 78277 61440 52191 40960 30104997707 5000000000 17635911406026010382631220956)
    (Row.mk 52191 40960 9787 7680 3763645239 625000000 3306958843951831834798022377)
    (Row.mk 9787 7680 156611 122880 3763645239 625000000 52914948774616750813314549535)
    (Row.mk 156611 122880 5221 4096 3763645239 625000000 1763951867741439007140105513) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C00
end

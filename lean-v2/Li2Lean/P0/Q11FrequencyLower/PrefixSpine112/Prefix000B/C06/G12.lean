/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5671 10240 68071 122880 1256648659 400000000 35885449091875189140366369392)
    (Row.mk 68071 122880 6809 12288 1256648659 400000000 3588917297124574021702140816)
    (Row.mk 6809 12288 22703 40960 1256648659 400000000 11964298935503504605145847281)
    (Row.mk 22703 40960 2129 3840 31447103929 10000000000 1121769393677601132506909043)
    (Row.mk 2129 3840 68147 122880 31447103929 10000000000 35900344344777627938399310140)
    (Row.mk 68147 122880 11361 20480 31447103929 10000000000 5984011341301233917104411057) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C06
end

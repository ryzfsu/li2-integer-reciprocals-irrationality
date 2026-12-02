/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23027 20480 138181 122880 14194935081 2500000000 49408969441552523197761337488)
    (Row.mk 138181 122880 3455 3072 14194935081 2500000000 1235314787477854608383735314)
    (Row.mk 3455 3072 46073 40960 14194935081 2500000000 16472071179925460408238521752)
    (Row.mk 46073 40960 69119 61440 56792521839 10000000000 24709917781771414806776858540)
    (Row.mk 69119 61440 138257 122880 56792521839 10000000000 49423457570417244142985464457)
    (Row.mk 138257 122880 11523 10240 56792521839 10000000000 4118923296700278195664852009) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C00
end

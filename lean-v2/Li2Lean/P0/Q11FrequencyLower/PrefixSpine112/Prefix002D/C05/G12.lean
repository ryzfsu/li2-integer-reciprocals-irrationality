/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8673 10240 20819 24576 9397051893 2000000000 8575930331154075643330990023)
    (Row.mk 20819 24576 52057 61440 9397051893 2000000000 21441655648621143395240792302)
    (Row.mk 52057 61440 34711 40960 9397051893 2000000000 14295656970953534387646421334)
    (Row.mk 34711 40960 13019 15360 2937826799 625000000 5361328812828993144711279844)
    (Row.mk 13019 15360 104171 122880 2937826799 625000000 42894290066562928293227018144)
    (Row.mk 104171 122880 3473 4096 2937826799 625000000 1429931653488672192796516203) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C05
end

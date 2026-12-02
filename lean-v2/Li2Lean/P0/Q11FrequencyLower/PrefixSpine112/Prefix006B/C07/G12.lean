/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2601 2048 156079 122880 30071397779 5000000000 52813939963798630535378425525)
    (Row.mk 156079 122880 78049 61440 30071397779 5000000000 26408773803900089276432953476)
    (Row.mk 78049 61440 52039 40960 30071397779 5000000000 17607051745988144559184416192)
    (Row.mk 52039 40960 19517 15360 60151251039 10000000000 6603095356786778866763371553)
    (Row.mk 19517 15360 31231 24576 60151251039 10000000000 10565674091358480912383032435)
    (Row.mk 31231 24576 26029 20480 60151251039 10000000000 8805329674243631335893832769) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C07
end

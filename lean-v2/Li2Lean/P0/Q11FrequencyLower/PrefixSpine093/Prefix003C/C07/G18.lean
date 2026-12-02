/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 19341 20480 23213 24576 10182101501 2000000000 9036072713125447290523431773)
    (Row.mk 23213 24576 29021 30720 10182101501 2000000000 11296002035294321944610707955)
    (Row.mk 29021 30720 38701 40960 10182101501 2000000000 15062550898208446411720983691)
    (Row.mk 38701 40960 58061 61440 25463965871 5000000000 22595648612988369109360814436)
    (Row.mk 58061 61440 116141 122880 25463965871 5000000000 45194941735236830367785987676)
    (Row.mk 116141 122880 121 128 25463965871 5000000000 47081860648344749546334135) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C07
end

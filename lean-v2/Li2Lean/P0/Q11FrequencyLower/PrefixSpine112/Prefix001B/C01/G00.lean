/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3339 5120 16031 24576 37397622933 10000000000 7649095770842609308307204636)
    (Row.mk 16031 24576 40087 61440 37397622933 10000000000 19124588612023464643829267019)
    (Row.mk 40087 61440 26731 40960 37397622933 10000000000 12750958519148582568613366558)
    (Row.mk 26731 40960 20053 30720 7484727547 2000000000 9564143463605017132560731281)
    (Row.mk 20053 30720 80231 122880 7484727547 2000000000 38260272114980454305391321507)
    (Row.mk 80231 122880 2675 4096 7484727547 2000000000 1275465677971248779609897591) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C01
end

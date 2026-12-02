/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 14591 20480 17513 24576 40639645933 10000000000 7937035829295530403873115742)
    (Row.mk 17513 24576 2737 3840 40639645933 10000000000 1240277002156189488851125201)
    (Row.mk 2737 3840 29201 40960 40639645933 10000000000 13230849652968765225480615023)
    (Row.mk 29201 40960 43811 61440 813270971 200000000 19848116908105715005063946695)
    (Row.mk 43811 61440 87641 122880 813270971 200000000 39699918640922545083256310384)
    (Row.mk 87641 122880 1461 2048 813270971 200000000 661726723884145264738052067) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C01
end

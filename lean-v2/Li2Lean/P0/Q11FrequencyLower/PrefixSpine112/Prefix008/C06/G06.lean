/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 30171 20480 36209 24576 30864020789 5000000000 11508685636227080296155865319)
    (Row.mk 36209 24576 22633 15360 30864020789 5000000000 7193377477865899728114371659)
    (Row.mk 22633 15360 60361 40960 30864020789 5000000000 19183537151340210491229655413)
    (Row.mk 60361 40960 90551 61440 61723038377 10000000000 28777101537208852649676589784)
    (Row.mk 90551 61440 181121 122880 61723038377 10000000000 57557794684120421668276545129)
    (Row.mk 181121 122880 3019 2048 61723038377 10000000000 959356438052179707351776656) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C06
end

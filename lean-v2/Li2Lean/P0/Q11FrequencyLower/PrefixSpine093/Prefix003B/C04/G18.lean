/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3701 4096 111049 122880 12332634177 2500000000 44217405535038788207530698166)
    (Row.mk 111049 122880 27767 30720 12332634177 2500000000 11055264034543843231256892235)
    (Row.mk 27767 30720 37029 40960 12332634177 2500000000 14741568905911472373452370987)
    (Row.mk 37029 40960 55553 61440 49349011637 10000000000 22114178636860879508822207352)
    (Row.mk 55553 61440 22225 24576 49349011637 10000000000 8846401561228646975192459942)
    (Row.mk 22225 24576 4631 5120 49349011637 10000000000 1843152429791861624590552572) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C04
end

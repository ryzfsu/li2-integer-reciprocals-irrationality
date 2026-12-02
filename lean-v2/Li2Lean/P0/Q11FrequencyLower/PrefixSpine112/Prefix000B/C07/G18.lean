/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 11437 20480 68641 122880 1982726367 625000000 35997146342547243760650818773)
    (Row.mk 68641 122880 3433 6144 1982726367 625000000 1800043445234585938948045377)
    (Row.mk 3433 6144 22893 40960 1982726367 625000000 12001530474379890122709963810)
    (Row.mk 22893 40960 34349 61440 15877093127 5000000000 18004156948952325245663480701)
    (Row.mk 34349 61440 68717 122880 15877093127 5000000000 36012036329000205349393626971)
    (Row.mk 68717 122880 179 320 15877093127 5000000000 93791038324062175479129870) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C07
end

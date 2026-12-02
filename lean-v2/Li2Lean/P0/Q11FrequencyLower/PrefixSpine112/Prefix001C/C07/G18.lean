/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14477 20480 86881 122880 8070326849 2000000000 39552500139131339348656519515)
    (Row.mk 86881 122880 4345 6144 8070326849 2000000000 1977809312088400845259710720)
    (Row.mk 4345 6144 28973 40960 8070326849 2000000000 13186624103821084470247064639)
    (Row.mk 28973 40960 43469 61440 8075143757 2000000000 19781779174113128080019375649)
    (Row.mk 43469 61440 86957 122880 8075143757 2000000000 39567244352066228934621423254)
    (Row.mk 86957 122880 453 640 8075143757 2000000000 206098595432251937523592990) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C07
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 18277 20480 109681 122880 48883519207 10000000000 43954499766567073266822983433)
    (Row.mk 109681 122880 5485 6144 48883519207 10000000000 2197907604137892132378808108)
    (Row.mk 5485 6144 36573 40960 48883519207 10000000000 14653934791648500031520615028)
    (Row.mk 36573 40960 54869 61440 2445114197 500000000 21982728321568013778562703550)
    (Row.mk 54869 61440 109757 122880 2445114197 500000000 43969108887335404957766344765)
    (Row.mk 109757 122880 2287 2560 2445114197 500000000 916099189740616879021096461) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C01
end

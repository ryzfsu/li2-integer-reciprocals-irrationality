/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1537 2048 92239 122880 4255083277 1000000000 40590709075781005462184039692)
    (Row.mk 92239 122880 46129 61440 4255083277 1000000000 20297193120584719624569413585)
    (Row.mk 46129 61440 30759 40960 4255083277 1000000000 13532687792026590911841117557)
    (Row.mk 30759 40960 11537 15360 4257354191 1000000000 5075217560065035844376616889)
    (Row.mk 11537 15360 18463 24576 4257354191 1000000000 8121083510899851814625674176)
    (Row.mk 18463 24576 15389 20480 4257354191 1000000000 6768182433004160731447853922) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C03
end

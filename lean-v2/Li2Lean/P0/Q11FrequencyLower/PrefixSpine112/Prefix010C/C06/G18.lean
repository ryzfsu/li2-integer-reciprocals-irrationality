/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 36289 20480 217753 122880 12280294157 2000000000 64464666800906427488244315899)
    (Row.mk 217753 122880 54443 30720 12280294157 2000000000 16117060245936311174520981033)
    (Row.mk 54443 30720 72597 40960 12280294157 2000000000 21490605052991565916906326225)
    (Row.mk 72597 40960 21781 12288 959466549 156250000 6447538932659605211509041773)
    (Row.mk 21781 12288 217829 122880 959466549 156250000 64478963486610572976858242215)
    (Row.mk 217829 122880 9077 5120 959466549 156250000 2686772401625813551603396562) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C06
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1913 1280 183667 122880 15337286659 2500000000 58038974467829054699435793218)
    (Row.mk 183667 122880 91843 61440 15337286659 2500000000 29021282325982736939957403031)
    (Row.mk 91843 61440 12247 8192 15337286659 2500000000 3869743655045014197252416158)
    (Row.mk 12247 8192 45931 30720 3066754417 500000000 14512436247240051624286756345)
    (Row.mk 45931 30720 183743 122880 3066754417 500000000 58053335141822388571925044402)
    (Row.mk 183743 122880 30627 20480 3066754417 500000000 9676154214043948796005388217) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C04
end

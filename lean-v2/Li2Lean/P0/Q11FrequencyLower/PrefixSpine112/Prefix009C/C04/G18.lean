/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6741 4096 202249 122880 60447045281 10000000000 61545476583521960375693330612)
    (Row.mk 202249 122880 50567 30720 60447045281 10000000000 15387264356188182255592948831)
    (Row.mk 50567 30720 67429 40960 60447045281 10000000000 20517546085746422296082294944)
    (Row.mk 67429 40960 101153 61440 60449354359 10000000000 30778109540491549987362977258)
    (Row.mk 101153 61440 40465 24576 60449354359 10000000000 12311959979197150784886379716)
    (Row.mk 40465 24576 8431 5120 60449354359 10000000000 2565140862593698084221235818) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C04
end

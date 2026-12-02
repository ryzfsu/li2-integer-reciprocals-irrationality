/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2599 4096 77989 122880 3639566747 1000000000 37823623151622083896027559946)
    (Row.mk 77989 122880 9751 15360 3639566747 1000000000 4728415718174517306886898499)
    (Row.mk 9751 15360 26009 40960 3639566747 1000000000 12610342767167503095861079769)
    (Row.mk 26009 40960 39023 61440 9105594089 2500000000 18917365409976127509735755282)
    (Row.mk 39023 61440 15613 24576 9105594089 2500000000 7567686660151285967182412425)
    (Row.mk 15613 24576 6507 10240 9105594089 2500000000 3153511311993840290292640042) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C04
end

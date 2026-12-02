/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5525 4096 165769 122880 3066682161 500000000 54652102590454762386621835715)
    (Row.mk 165769 122880 41447 30720 3066682161 500000000 13663925882221357359532944040)
    (Row.mk 41447 30720 55269 40960 3066682161 500000000 18219768151609495139012025483)
    (Row.mk 55269 40960 82913 61440 30669517289 5000000000 27331452684143199096152971796)
    (Row.mk 82913 61440 33169 24576 30669517289 5000000000 10933301253852326994823489857)
    (Row.mk 33169 24576 6911 5120 30669517289 5000000000 2277921131573194263086421896) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C04
end

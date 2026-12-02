/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 35757 20480 214561 122880 15290904809 2500000000 63864095033620162790234756893)
    (Row.mk 214561 122880 10729 6144 15290904809 2500000000 3193383525651371099911526311)
    (Row.mk 10729 6144 71533 40960 15290904809 2500000000 21290415328202877166750160407)
    (Row.mk 71533 40960 107309 61440 12233544423 2000000000 31937410724182552757263603409)
    (Row.mk 107309 61440 214637 122880 12233544423 2000000000 63878396904298157962174706728)
    (Row.mk 214637 122880 559 320 12233544423 2000000000 166359303001065371008523856) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C07
end

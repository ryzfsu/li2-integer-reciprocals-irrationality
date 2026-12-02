/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 559 320 42935 24576 61171830547 10000000000 12777109558539850471390730956)
    (Row.mk 42935 24576 107347 61440 61171830547 10000000000 31944561612584960330741438324)
    (Row.mk 107347 61440 71571 40960 61171830547 10000000000 21297566216607473371449263076)
    (Row.mk 71571 40960 53683 30720 30587972263 5000000000 15974068516664515788085067359)
    (Row.mk 53683 30720 214751 122880 30587972263 5000000000 63899849475678161915641719920)
    (Row.mk 214751 122880 7159 4096 30587972263 5000000000 2130114162562800941596921707) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C00
end

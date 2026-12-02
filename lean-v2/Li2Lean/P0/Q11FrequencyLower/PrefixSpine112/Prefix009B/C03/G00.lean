/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8241 5120 197803 122880 60309232637 10000000000 60707315965608391501679605096)
    (Row.mk 197803 122880 98911 61440 60309232637 10000000000 30355449447868244086217417104)
    (Row.mk 98911 61440 65947 40960 60309232637 10000000000 20238160605584389856631239539)
    (Row.mk 65947 40960 9893 6144 30155201367 5000000000 3035903236433002433225012100)
    (Row.mk 9893 6144 197879 122880 30155201367 5000000000 60721647631458738041901205660)
    (Row.mk 197879 122880 32983 20480 30155201367 5000000000 10120871754191808317177027733) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C03
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17517 20480 105121 122880 47342798843 10000000000 43077235462185708278638140453)
    (Row.mk 105121 122880 5257 6144 47342798843 10000000000 2154044685848844401270892710)
    (Row.mk 5257 6144 35053 40960 47342798843 10000000000 14361517315422854851255143662)
    (Row.mk 35053 40960 52589 61440 5920317991 1250000000 21544105075033616329305031495)
    (Row.mk 52589 61440 105197 122880 5920317991 1250000000 43091868328379384884174502721)
    (Row.mk 105197 122880 137 160 5920317991 1250000000 56113966772410822298136368) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C07
end

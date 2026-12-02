/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5581 5120 133963 122880 27899823251 5000000000 48604447365849298126984228301)
    (Row.mk 133963 122880 66991 61440 27899823251 5000000000 24304036634578756322016377532)
    (Row.mk 66991 61440 44667 40960 27899823251 5000000000 16203899718237727539617136104)
    (Row.mk 44667 40960 6701 6144 13953334451 2500000000 2430766251126014008756794479)
    (Row.mk 6701 6144 134039 122880 13953334451 2500000000 48618950872582776232221107625)
    (Row.mk 134039 122880 22343 20480 13953334451 2500000000 8103762784150773417590787952) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C07
end

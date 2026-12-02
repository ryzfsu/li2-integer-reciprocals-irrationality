/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2335 2048 140119 122880 11441457513 2000000000 49778332897027604601872948862)
    (Row.mk 140119 122880 70069 61440 11441457513 2000000000 24890976624897745693415877921)
    (Row.mk 70069 61440 46719 40960 11441457513 2000000000 16595191195345763740432180319)
    (Row.mk 46719 40960 8761 7680 2288785691 400000000 3111824619109788068992008601)
    (Row.mk 8761 7680 28039 24576 2288785691 400000000 9958562841791409793653805865)
    (Row.mk 28039 24576 23369 20480 2288785691 400000000 8299405749273702280617067998) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C04
end

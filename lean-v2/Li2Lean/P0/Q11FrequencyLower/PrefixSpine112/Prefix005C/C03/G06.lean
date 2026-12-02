/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23863 20480 143197 122880 57856179997 10000000000 50364617006977447103735793203)
    (Row.mk 143197 122880 8951 7680 57856179997 10000000000 3148014670550140960572675945)
    (Row.mk 8951 7680 9549 8192 57856179997 10000000000 3358123495644758118496746259)
    (Row.mk 9549 8192 71627 61440 57867842281 10000000000 25187735062294116947269674517)
    (Row.mk 71627 61440 143273 122880 57867842281 10000000000 50379087798556278283812345539)
    (Row.mk 143273 122880 11941 10240 57867842281 10000000000 4198558788048245042206059271) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C03
end

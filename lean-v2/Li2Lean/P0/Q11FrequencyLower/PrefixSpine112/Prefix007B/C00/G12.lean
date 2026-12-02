/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2791 2048 167479 122880 61486023681 10000000000 54976137324584077610412791151)
    (Row.mk 167479 122880 83749 61440 61486023681 10000000000 27489868574468366446024862737)
    (Row.mk 83749 61440 55839 40960 61486023681 10000000000 18327778987007090917687462231)
    (Row.mk 55839 40960 10471 7680 6149076129 1000000000 3436683547552506665733590387)
    (Row.mk 10471 7680 33511 24576 6149076129 1000000000 10998107309679128681447878504)
    (Row.mk 33511 24576 27929 20480 6149076129 1000000000 9165689387281715199970846869) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C00
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2789 4096 83689 122880 1948903011 500000000 38932759729875819099204573279)
    (Row.mk 83689 122880 20927 30720 1948903011 500000000 9734112875066913324658304390)
    (Row.mk 20927 30720 27909 40960 1948903011 500000000 12980047745373311170218771039)
    (Row.mk 27909 40960 41873 61440 39003025369 10000000000 19471917468721241206362889414)
    (Row.mk 41873 61440 16753 24576 39003025369 10000000000 7789505320849023773241302184)
    (Row.mk 16753 24576 3491 5120 39003025369 10000000000 1622967426522402413261325438) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C00
end

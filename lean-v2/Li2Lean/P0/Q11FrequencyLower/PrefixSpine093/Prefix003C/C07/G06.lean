/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 19303 20480 115837 122880 12710172993 2500000000 45136626933121776732309901118)
    (Row.mk 115837 122880 7241 7680 12710172993 2500000000 2821266985894597751515526910)
    (Row.mk 7241 7680 7725 8192 12710172993 2500000000 3009594439555936357349109624)
    (Row.mk 7725 8192 57947 61440 50858163649 10000000000 22573780695101794640489371291)
    (Row.mk 57947 61440 115913 122880 50858163649 10000000000 45151206164912562561057319850)
    (Row.mk 115913 122880 9661 10240 50858163649 10000000000 3762904243122610850806040642) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C07
end

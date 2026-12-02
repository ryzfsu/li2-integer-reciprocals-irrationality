/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14173 20480 85057 122880 39572783713 10000000000 39198479496912761717774069950)
    (Row.mk 85057 122880 21269 30720 39572783713 10000000000 9800542201334453738061578888)
    (Row.mk 21269 30720 5673 8192 39572783713 10000000000 2613723871994726995058792989)
    (Row.mk 5673 8192 42557 61440 19798682329 5000000000 19604773660335792167325716962)
    (Row.mk 42557 61440 85133 122880 19798682329 5000000000 39213236527599402192010768313)
    (Row.mk 85133 122880 887 1280 19798682329 5000000000 408509642715769831569952400) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C03
end

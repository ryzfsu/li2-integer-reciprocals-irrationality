/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14373 10240 34499 24576 61808610791 10000000000 11185214446934385715047352831)
    (Row.mk 34499 24576 86257 61440 61808610791 10000000000 27964834450996349036602941844)
    (Row.mk 86257 61440 57511 40960 61808610791 10000000000 18644421852553298327025432265)
    (Row.mk 57511 40960 21569 15360 30905535741 5000000000 6992107775209470902517828914)
    (Row.mk 21569 15360 172571 122880 30905535741 5000000000 55940458834042562126305618437)
    (Row.mk 172571 122880 5753 4096 30905535741 5000000000 1864801848492084215008831587) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C03
end

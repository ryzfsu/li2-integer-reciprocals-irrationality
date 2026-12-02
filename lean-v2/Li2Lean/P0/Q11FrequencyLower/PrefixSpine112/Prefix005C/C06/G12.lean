/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2411 2048 144679 122880 58155150243 10000000000 50646751654463829720675411046)
    (Row.mk 144679 122880 72349 61440 58155150243 10000000000 25325184070995969418474188267)
    (Row.mk 72349 61440 48239 40960 58155150243 10000000000 16884661537943167848575772109)
    (Row.mk 48239 40960 4523 3840 2908323583 500000000 1583050033436871384837065673)
    (Row.mk 4523 3840 28951 24576 2908323583 500000000 10132243502089288127554927727)
    (Row.mk 28951 24576 24129 20480 2908323583 500000000 8444138989205421839096155811) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C06
end

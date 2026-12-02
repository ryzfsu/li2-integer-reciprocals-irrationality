/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 10943 20480 65677 122880 7521430619 2500000000 35415882649609507979695217593)
    (Row.mk 65677 122880 2053 3840 7521430619 2500000000 1106862881192742061904789656)
    (Row.mk 2053 3840 4381 8192 7521430619 2500000000 2361556113389513795367733861)
    (Row.mk 4381 8192 32867 61440 30118243681 10000000000 17713535578824440797407513764)
    (Row.mk 32867 61440 65753 122880 30118243681 10000000000 35430800568600754460889058480)
    (Row.mk 65753 122880 5481 10240 30118243681 10000000000 2952877494476066978322995184) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C01
end

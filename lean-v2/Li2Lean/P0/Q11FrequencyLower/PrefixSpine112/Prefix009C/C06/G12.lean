/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16919 10240 203047 122880 60480459793 10000000000 61695864403909969079951055403)
    (Row.mk 203047 122880 101533 61440 60480459793 10000000000 30849722439596412594060132070)
    (Row.mk 101533 61440 13539 8192 60480459793 10000000000 4113535023053015658641981290)
    (Row.mk 13539 8192 6347 3840 15120733609 2500000000 1928331431366209661818942816)
    (Row.mk 6347 3840 203123 122880 15120733609 2500000000 61710186252964758753232507350)
    (Row.mk 203123 122880 33857 20480 15120733609 2500000000 10285627782255815653308779679) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C06
end

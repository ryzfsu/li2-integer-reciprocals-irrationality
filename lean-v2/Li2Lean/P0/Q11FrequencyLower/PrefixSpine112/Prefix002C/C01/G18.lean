/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 16453 20480 98737 122880 45051576173 10000000000 41846575489482389124746938420)
    (Row.mk 98737 122880 24689 30720 45051576173 10000000000 10462560673682558750197653117)
    (Row.mk 24689 30720 6585 8192 45051576173 10000000000 2790260658144150629081387934)
    (Row.mk 6585 8192 49397 61440 45072744939 10000000000 20928788510892886666690277446)
    (Row.mk 49397 61440 98813 122880 45072744939 10000000000 41861244143608084977370071786)
    (Row.mk 98813 122880 2059 2560 45072744939 10000000000 872185650784093750775868735) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C01
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 29373 20480 176257 122880 12379963043 2000000000 56637987912946346962771160637)
    (Row.mk 176257 122880 44069 30720 12379963043 2000000000 14160395578991710640770581670)
    (Row.mk 44069 30720 11753 8192 12379963043 2000000000 3776345113851178538885380016)
    (Row.mk 11753 8192 88157 61440 30949977759 5000000000 28324385544175494600934337047)
    (Row.mk 88157 61440 176333 122880 30949977759 5000000000 56652365457718911048681138859)
    (Row.mk 176333 122880 1837 1280 30949977759 5000000000 590166248082016439636080766) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C03
end

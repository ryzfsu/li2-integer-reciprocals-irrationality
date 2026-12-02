/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 17783 20480 106717 122880 11972745759 2500000000 43384440587914347553287267756)
    (Row.mk 106717 122880 6671 7680 11972745759 2500000000 2711756045198472290222924505)
    (Row.mk 6671 7680 7117 8192 11972745759 2500000000 2892783522231671532278092589)
    (Row.mk 7117 8192 53387 61440 47910382169 10000000000 21697704459409602862109079050)
    (Row.mk 53387 61440 106793 122880 47910382169 10000000000 43399064979214261843750304624)
    (Row.mk 106793 122880 8901 10240 47910382169 10000000000 3616893417888878846223914214) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C03
end

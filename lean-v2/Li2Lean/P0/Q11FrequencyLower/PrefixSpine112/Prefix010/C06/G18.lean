/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 35073 20480 210457 122880 237828501 39062500 63091605804161007336965855799)
    (Row.mk 210457 122880 52619 30720 237828501 39062500 15773795751327260996040217887)
    (Row.mk 52619 30720 14033 8192 237828501 39062500 4206584013222669959528650994)
    (Row.mk 14033 8192 105257 61440 60887746129 10000000000 31551168691627701998245888881)
    (Row.mk 105257 61440 210533 122880 60887746129 10000000000 63105914560056487911932973889)
    (Row.mk 210533 122880 8773 5120 60887746129 10000000000 2629562155364361705845733718) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C06
end

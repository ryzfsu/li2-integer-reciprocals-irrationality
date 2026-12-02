/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3929 4096 117889 122880 51462208209 10000000000 45530142791555646994542373464)
    (Row.mk 117889 122880 29477 30720 51462208209 10000000000 11383446317362293577880053403)
    (Row.mk 29477 30720 39309 40960 51462208209 10000000000 15179142575248714105783906429)
    (Row.mk 39309 40960 58973 61440 51479253641 10000000000 22770535080225866503216531906)
    (Row.mk 58973 61440 23593 24576 51479253641 10000000000 9108942514714225336945941811)
    (Row.mk 23593 24576 1229 1280 51479253641 10000000000 474462030886557312192459013) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C03
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 19417 20480 116521 122880 51049569449 10000000000 45267827289480992138403000441)
    (Row.mk 116521 122880 5827 6144 51049569449 10000000000 2263573566802768947385761947)
    (Row.mk 5827 6144 38853 40960 51049569449 10000000000 15091705120218539955003615917)
    (Row.mk 38853 40960 58289 61440 5106689887 1000000000 22639379681643510156791361124)
    (Row.mk 58289 61440 116597 122880 5106689887 1000000000 45282403343954883976974474827)
    (Row.mk 116597 122880 4859 5120 5106689887 1000000000 1886918637611021366654421538) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C00
end

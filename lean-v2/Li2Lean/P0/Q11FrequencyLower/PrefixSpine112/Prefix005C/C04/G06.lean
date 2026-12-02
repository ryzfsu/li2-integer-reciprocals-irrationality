/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23939 20480 143653 122880 57949113503 10000000000 50451437933948888969932715655)
    (Row.mk 143653 122880 17959 15360 57949113503 10000000000 6306881909222979453534108761)
    (Row.mk 17959 15360 47897 40960 57949113503 10000000000 16819557532581772018678647729)
    (Row.mk 47897 40960 14371 12288 57960671483 10000000000 5046228990583674385988870121)
    (Row.mk 14371 12288 143729 122880 57960671483 10000000000 50465907198061531652798303684)
    (Row.mk 143729 122880 11979 10240 57960671483 10000000000 4205793706201924254533261736) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C04
end

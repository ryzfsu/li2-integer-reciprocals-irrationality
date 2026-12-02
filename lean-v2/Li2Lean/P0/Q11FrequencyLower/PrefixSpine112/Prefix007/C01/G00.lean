/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1367 1024 164059 122880 61162342051 10000000000 54327966683076594404967284957)
    (Row.mk 164059 122880 82039 61440 61162342051 10000000000 27165784377790783946681806541)
    (Row.mk 82039 61440 54699 40960 61162342051 10000000000 18111723605124698704332509684)
    (Row.mk 54699 40960 41029 30720 61168343879 10000000000 13584693215614176786882828478)
    (Row.mk 41029 30720 32827 24576 61168343879 10000000000 10868474979366385680283776109)
    (Row.mk 32827 24576 27359 20480 61168343879 10000000000 9057662819750381100022795552) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C01
end

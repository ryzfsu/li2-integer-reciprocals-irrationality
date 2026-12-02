/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15769 20480 94633 122880 21746324617 5000000000 41053794564735940616395677339)
    (Row.mk 94633 122880 23663 30720 21746324617 5000000000 10264366988527735073087143114)
    (Row.mk 23663 30720 31557 40960 21746324617 5000000000 13687047104675842363350970462)
    (Row.mk 31557 40960 9469 12288 43514777563 10000000000 4106481464449360641616960618)
    (Row.mk 9469 12288 94709 122880 43514777563 10000000000 41068487945517080785625459679)
    (Row.mk 94709 122880 3947 5120 43514777563 10000000000 1711340050712743742623456173) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C00
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3199 2560 153571 122880 14938844479 2500000000 52337608369777859047791629307)
    (Row.mk 153571 122880 15359 12288 14938844479 2500000000 5234121786549949941537943553)
    (Row.mk 15359 12288 51203 40960 14938844479 2500000000 17448275782334206950529195204)
    (Row.mk 51203 40960 38407 30720 59764511269 10000000000 13087109203572541125831873836)
    (Row.mk 38407 30720 153647 122880 59764511269 10000000000 52352046267365070694806810324)
    (Row.mk 153647 122880 25611 20480 59764511269 10000000000 8725942617705046487970163335) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C02
end

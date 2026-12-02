/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14249 20480 85513 122880 621390477 156250000 39287013578027782572449674777)
    (Row.mk 85513 122880 21383 30720 621390477 156250000 9822675519218706864777643021)
    (Row.mk 21383 30720 28517 40960 621390477 156250000 13098130180702720358356390433)
    (Row.mk 28517 40960 8557 12288 7958689151 2000000000 3929807897373724823453190006)
    (Row.mk 8557 12288 85589 122880 7958689151 2000000000 39301767371771550112437482828)
    (Row.mk 85589 122880 3567 5120 7958689151 2000000000 1637727322342521843593556909) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C04
end

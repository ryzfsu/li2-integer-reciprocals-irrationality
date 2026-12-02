/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1343 1280 128947 122880 27273803043 5000000000 47646575334100514433682968237)
    (Row.mk 128947 122880 64483 61440 27273803043 5000000000 23825103033429606163371228989)
    (Row.mk 64483 61440 8599 8192 27273803043 5000000000 3176922452051540827244360338)
    (Row.mk 8599 8192 32251 30720 13640588687 2500000000 11914366868961630417221362791)
    (Row.mk 32251 30720 129023 122880 13640588687 2500000000 47661098152083745762110049620)
    (Row.mk 129023 122880 21507 20480 13640588687 2500000000 7944121468248181501474303876) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C04
end

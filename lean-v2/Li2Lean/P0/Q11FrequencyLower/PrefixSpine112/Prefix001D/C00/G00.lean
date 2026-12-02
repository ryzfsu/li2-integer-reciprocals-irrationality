/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 453 640 17399 24576 40399788083 10000000000 7914923252202776426004527660)
    (Row.mk 17399 24576 43507 61440 40399788083 10000000000 19789151083069976281643569618)
    (Row.mk 43507 61440 29011 40960 40399788083 10000000000 13193996012793257683383096569)
    (Row.mk 29011 40960 21763 30720 8084768429 2000000000 9896418469435632457945592534)
    (Row.mk 21763 30720 87071 122880 8084768429 2000000000 39589359684237405646414767999)
    (Row.mk 87071 122880 2903 4096 8084768429 2000000000 1319768181929119324367890611) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C00
end

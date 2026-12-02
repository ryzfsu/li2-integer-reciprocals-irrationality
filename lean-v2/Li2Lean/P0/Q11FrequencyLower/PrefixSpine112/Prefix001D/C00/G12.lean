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

theorem g12 : chainSix packedCoefficients
    (Row.mk 7267 10240 87223 122880 40495913119 10000000000 39618844954053471317839527627)
    (Row.mk 87223 122880 43621 61440 40495913119 10000000000 19811265232575032253933380317)
    (Row.mk 43621 61440 29087 40960 40495913119 10000000000 13208738647823470608729198054)
    (Row.mk 29087 40960 1091 1536 20259953211 5000000000 495373767362795719888223004)
    (Row.mk 1091 1536 87299 122880 20259953211 5000000000 39633586801818942638202267976)
    (Row.mk 87299 122880 14553 20480 20259953211 5000000000 6606212030310900720418195554) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C00
end

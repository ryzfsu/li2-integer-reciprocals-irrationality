/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 451 256 216499 122880 61306133129 10000000000 64228753845574229765645362926)
    (Row.mk 216499 122880 108259 61440 61306133129 10000000000 32116164266721649790551158198)
    (Row.mk 108259 61440 72179 40960 61306133129 10000000000 21411967737872951307316954702)
    (Row.mk 72179 40960 54139 30720 61310415419 10000000000 16059869471525544282984535177)
    (Row.mk 54139 30720 43315 24576 61310415419 10000000000 12848610510178910653237838382)
    (Row.mk 43315 24576 36099 20480 61310415419 10000000000 10707771201332877681881467697) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C04
end

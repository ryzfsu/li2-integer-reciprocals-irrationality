/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30741 20480 36893 24576 12212458739 2000000000 11637950649268358228215326903)
    (Row.mk 36893 24576 46121 30720 12212458739 2000000000 14548335748554440498231845420)
    (Row.mk 46121 30720 61501 40960 12212458739 2000000000 19398977577249296397196235842)
    (Row.mk 61501 40960 92261 61440 12208568923 2000000000 29100261229467043547134730615)
    (Row.mk 92261 61440 184541 122880 12208568923 2000000000 58204112175778269580392479008)
    (Row.mk 184541 122880 769 512 12208568923 2000000000 242532091176176458548938802) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C05
end

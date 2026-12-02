/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 963 1280 92467 122880 42641585137 10000000000 40634833050707856888652527686)
    (Row.mk 92467 122880 46243 61440 42641585137 10000000000 20319254925452473907507327281)
    (Row.mk 46243 61440 6167 8192 42641585137 10000000000 2709479108048207084370559755)
    (Row.mk 6167 8192 23131 30720 10666059549 2500000000 10161465840042644087924717828)
    (Row.mk 23131 30720 92543 122880 10666059549 2500000000 40649540069255599134055657524)
    (Row.mk 92543 122880 15427 20480 10666059549 2500000000 6775536124664402103982323963) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C04
end

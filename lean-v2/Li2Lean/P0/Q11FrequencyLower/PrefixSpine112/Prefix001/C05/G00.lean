/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3263 5120 78331 122880 228472741 62500000 37890264085409725188683292811)
    (Row.mk 78331 122880 7835 12288 228472741 62500000 3789396600285382570082664770)
    (Row.mk 7835 12288 26123 40960 228472741 62500000 12632555960942873388493532026)
    (Row.mk 26123 40960 19597 30720 18291117399 5000000000 9475342431336271905443024865)
    (Row.mk 19597 30720 78407 122880 18291117399 5000000000 37905071530414202708865528434)
    (Row.mk 78407 122880 13071 20480 18291117399 5000000000 6318128883007822611369900054) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C05
end

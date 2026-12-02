/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 9077 5120 217867 122880 30705126063 5000000000 64486111783824173519298347823)
    (Row.mk 217867 122880 108943 61440 30705126063 5000000000 32244842960512891077802911677)
    (Row.mk 108943 61440 14527 8192 30705126063 5000000000 4299550670041707680049329327)
    (Row.mk 14527 8192 54481 30720 30707324873 5000000000 16124208543156234106288872847)
    (Row.mk 54481 30720 217943 122880 30707324873 5000000000 64500408287025009316505934818)
    (Row.mk 217943 122880 36327 20480 30707324873 5000000000 10750663732304516179953871367) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C07
end

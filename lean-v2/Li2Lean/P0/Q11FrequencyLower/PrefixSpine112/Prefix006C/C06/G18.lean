/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 26561 20480 31877 24576 1515160761 250000000 10688292834551209736232876943)
    (Row.mk 31877 24576 39851 30720 1515160761 250000000 13361267362767743283067774927)
    (Row.mk 39851 30720 53141 40960 1515160761 250000000 17816224905343437753416337070)
    (Row.mk 53141 40960 79721 61440 30306966759 5000000000 26726139983818385749565457500)
    (Row.mk 79721 61440 159461 122880 30306966759 5000000000 53455885205893049543895544944)
    (Row.mk 159461 122880 1329 1024 30306966759 5000000000 445495753590015402922696046) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C06
end

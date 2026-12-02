/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 29 20 35639 24576 61879252453 10000000000 11400911918589395018696263960)
    (Row.mk 35639 24576 89107 61440 61879252453 10000000000 28504076431234784020526381871)
    (Row.mk 89107 61440 59411 40960 61879252453 10000000000 19003915373662514747499306204)
    (Row.mk 59411 40960 44563 30720 12375557797 2000000000 14253834842125746079643545818)
    (Row.mk 44563 30720 178271 122880 12375557797 2000000000 57018932605017968359198527317)
    (Row.mk 178271 122880 5943 4096 12375557797 2000000000 1900750861017819197453958584) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C00
end

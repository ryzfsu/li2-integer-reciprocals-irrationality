/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 569 1024 68299 122880 31539568119 10000000000 35930132736357378545426425952)
    (Row.mk 68299 122880 34159 61440 31539568119 10000000000 17966928043681624452567154257)
    (Row.mk 34159 61440 22779 40960 31539568119 10000000000 11979193131475890515309852540)
    (Row.mk 22779 40960 17089 30720 315703241 100000000 8985325664391075673149161393)
    (Row.mk 17089 30720 13675 24576 315703241 100000000 7189005175357358550134376009)
    (Row.mk 13675 24576 11399 20480 315703241 100000000 5991458175351464384937286540) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C07
end

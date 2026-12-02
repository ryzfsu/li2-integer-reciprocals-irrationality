/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4537 4096 136129 122880 28155672581 5000000000 49017686946030034870902115778)
    (Row.mk 136129 122880 34037 30720 28155672581 5000000000 12255327712711519130238284499)
    (Row.mk 34037 30720 45389 40960 28155672581 5000000000 16341644912784916159047039357)
    (Row.mk 45389 40960 68093 61440 28162286099 5000000000 24514279304279944250155629599)
    (Row.mk 68093 61440 27241 24576 28162286099 5000000000 9806436492293066639684383650)
    (Row.mk 27241 24576 1419 1280 28162286099 5000000000 510789648927863729447751552) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C03
end

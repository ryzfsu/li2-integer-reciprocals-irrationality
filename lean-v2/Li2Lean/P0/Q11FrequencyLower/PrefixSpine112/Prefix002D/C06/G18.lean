/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17441 20480 20933 24576 47184390783 10000000000 8597885936084072839892882866)
    (Row.mk 20933 24576 26171 30720 47184390783 10000000000 10748272137288482248952618795)
    (Row.mk 26171 30720 34901 40960 47184390783 10000000000 14332249130743812563506067105)
    (Row.mk 34901 40960 52361 61440 9440847069 2000000000 21500203104829719697485408921)
    (Row.mk 52361 61440 104741 122880 9440847069 2000000000 43004065001444480945835448099)
    (Row.mk 104741 122880 873 1024 9440847069 2000000000 358397698063275890883914531) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C06
end

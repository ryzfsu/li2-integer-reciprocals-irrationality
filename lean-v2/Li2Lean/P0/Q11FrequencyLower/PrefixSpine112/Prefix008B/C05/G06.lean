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

theorem g06 : chainSix packedCoefficients
    (Row.mk 30703 20480 184237 122880 61169559171 10000000000 58146675464156857109067380513)
    (Row.mk 184237 122880 2879 1920 61169559171 10000000000 908597895880194465337293174)
    (Row.mk 2879 1920 12285 8192 61169559171 10000000000 3876923679875945412810501070)
    (Row.mk 12285 8192 92147 61440 61135447897 10000000000 29078722524789491721599247223)
    (Row.mk 92147 61440 184313 122880 61135447897 10000000000 58161034890653772157529290875)
    (Row.mk 184313 122880 15361 10240 61135447897 10000000000 4847052060113788873210138142) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C05
end

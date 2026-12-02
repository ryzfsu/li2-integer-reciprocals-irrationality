/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 9153 5120 219691 122880 15388298457 2500000000 64829194470714829549806241982)
    (Row.mk 219691 122880 21971 12288 15388298457 2500000000 6483276788386863161245287804)
    (Row.mk 21971 12288 73243 40960 15388298457 2500000000 21612113763180233930243760782)
    (Row.mk 73243 40960 54937 30720 15389433017 2500000000 16209978671933069266591375619)
    (Row.mk 54937 30720 219767 122880 15389433017 2500000000 64843488078444594145819795545)
    (Row.mk 219767 122880 36631 20480 15389433017 2500000000 10807843576946481576729315940) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C03
end

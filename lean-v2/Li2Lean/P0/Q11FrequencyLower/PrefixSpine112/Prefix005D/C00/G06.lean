/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 24243 20480 145477 122880 14578111069 2500000000 50798630659555117857921305620)
    (Row.mk 145477 122880 18187 15360 14578111069 2500000000 6350280811370322701522554400)
    (Row.mk 18187 15360 9701 8192 14578111069 2500000000 3387057487121320398497400182)
    (Row.mk 9701 8192 72767 61440 11664715973 2000000000 25404739053565055407398240183)
    (Row.mk 72767 61440 145553 122880 11664715973 2000000000 50813093891896815025998260903)
    (Row.mk 145553 122880 12131 10240 11664715973 2000000000 4234725805093603046167255999) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C00
end

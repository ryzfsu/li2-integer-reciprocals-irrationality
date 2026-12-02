/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1647 1280 158131 122880 3021854241 500000000 53203486138696886206232075276)
    (Row.mk 158131 122880 15815 12288 3021854241 500000000 5320709230449271864612051865)
    (Row.mk 15815 12288 52723 40960 3021854241 500000000 17736899485584319715703827713)
    (Row.mk 52723 40960 39547 30720 30222479019 5000000000 13303576148870089873040200902)
    (Row.mk 39547 30720 158207 122880 30222479019 5000000000 53217910720677670708036565832)
    (Row.mk 158207 122880 26371 20480 30222479019 5000000000 8870252805391273844263714426) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C04
end

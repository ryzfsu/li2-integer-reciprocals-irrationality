/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 7387 4096 221629 122880 30854876727 5000000000 65193644285228129026341069055)
    (Row.mk 221629 122880 13853 7680 30854876727 5000000000 4074826058848127238681438554)
    (Row.mk 13853 7680 73889 40960 30854876727 5000000000 21733596530184992718626173093)
    (Row.mk 73889 40960 110843 61440 61714426121 10000000000 32602181116092082668016775322)
    (Row.mk 110843 61440 44341 24576 61714426121 10000000000 13041586973291761278124421426)
    (Row.mk 44341 24576 18477 10240 61714426121 10000000000 5434292291115009173621737437) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C07
end

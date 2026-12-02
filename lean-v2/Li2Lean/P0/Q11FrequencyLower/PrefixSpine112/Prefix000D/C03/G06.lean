/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12311 20480 14777 24576 17210252301 5000000000 7404592171984715663035083292)
    (Row.mk 14777 24576 4619 7680 17210252301 5000000000 2314166991054310135950978827)
    (Row.mk 4619 7680 24641 40960 17210252301 5000000000 12343460937883299371577647576)
    (Row.mk 24641 40960 36971 61440 6889735991 2000000000 18517046865139230012095047493)
    (Row.mk 36971 61440 73961 122880 6889735991 2000000000 37037804606766716824575798009)
    (Row.mk 73961 122880 1233 2048 6889735991 2000000000 617358590718778874500410969) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C03
end

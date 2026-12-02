/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1831 2560 87907 122880 40782835931 10000000000 39751502769581857718476295959)
    (Row.mk 87907 122880 43963 61440 40782835931 10000000000 19877593553234877098047257386)
    (Row.mk 43963 61440 5863 8192 40782835931 10000000000 2650591427393894553646528177)
    (Row.mk 5863 8192 21991 30720 637603881 156250000 9940638920726717512959621189)
    (Row.mk 21991 30720 87983 122880 637603881 156250000 39766239922474126022910760776)
    (Row.mk 87983 122880 14667 20480 637603881 156250000 6628320688269866563801763373) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C02
end

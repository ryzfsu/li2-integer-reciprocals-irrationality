/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12397 10240 148783 122880 460437281 78125000 51427554107638128498434950189)
    (Row.mk 148783 122880 74401 61440 460437281 78125000 25715583641228100687459404124)
    (Row.mk 74401 61440 49607 40960 460437281 78125000 17144926814095850333251918570)
    (Row.mk 49607 40960 3721 3072 29473159081 5000000000 1285959839678383387158308106)
    (Row.mk 3721 3072 148859 122880 29473159081 5000000000 51442006717002712047671632002)
    (Row.mk 148859 122880 24813 20480 29473159081 5000000000 8574269971982139499459791832) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C07
end

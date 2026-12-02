/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3757 5120 90187 122880 20861894349 5000000000 40193394013990242641430187798)
    (Row.mk 90187 122880 45103 61440 20861894349 5000000000 20098537260212735160952124935)
    (Row.mk 45103 61440 6015 8192 20861894349 5000000000 2680050333031326013597834075)
    (Row.mk 6015 8192 22561 30720 20873506351 5000000000 10051108859783030802107786505)
    (Row.mk 22561 30720 90263 122880 20873506351 5000000000 40208115851420787026153449585)
    (Row.mk 90263 122880 15047 20480 20873506351 5000000000 6701966038724082686597535587) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C07
end

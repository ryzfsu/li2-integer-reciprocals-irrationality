/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23103 20480 138637 122880 28440821599 5000000000 49495894166289190632599345228)
    (Row.mk 138637 122880 4333 3840 28440821599 5000000000 1546859869352719403407839405)
    (Row.mk 4333 3840 9245 8192 28440821599 5000000000 3300209163698284020817342167)
    (Row.mk 9245 8192 69347 61440 56894324849 10000000000 24753379537427299073602647875)
    (Row.mk 69347 61440 138713 122880 56894324849 10000000000 49510380677431722622274786928)
    (Row.mk 138713 122880 11561 10240 56894324849 10000000000 4126166855267443404140075120) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C01
end

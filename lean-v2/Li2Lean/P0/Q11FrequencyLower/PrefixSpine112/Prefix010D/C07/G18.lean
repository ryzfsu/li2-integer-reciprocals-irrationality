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

theorem g18 : chainSix packedCoefficients
    (Row.mk 36973 20480 221857 122880 30864233247 5000000000 65236515676037269837557765619)
    (Row.mk 221857 122880 55469 30720 30864233247 5000000000 16310022061043839516482386761)
    (Row.mk 55469 30720 14793 8192 30864233247 5000000000 4349577386998065052301659294)
    (Row.mk 14793 8192 110957 61440 61733154039 10000000000 32623616679212664543443445491)
    (Row.mk 110957 61440 221933 122880 61733154039 10000000000 65250805904539623799940719758)
    (Row.mk 221933 122880 289 160 61733154039 10000000000 84966638598066491515713482) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C07
end

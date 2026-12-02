/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5373 4096 161209 122880 60837910973 10000000000 53787510373208494756682341305)
    (Row.mk 161209 122880 40307 30720 60837910973 10000000000 13447778595401417765906700192)
    (Row.mk 40307 30720 53749 40960 60837910973 10000000000 17931572792301120948023843565)
    (Row.mk 53749 40960 80633 61440 950700831 156250000 26899161179552101367396055465)
    (Row.mk 80633 61440 32257 24576 950700831 156250000 10760385265642164531519595208)
    (Row.mk 32257 24576 6721 5120 950700831 156250000 2241897095176077242482427876) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C02
end

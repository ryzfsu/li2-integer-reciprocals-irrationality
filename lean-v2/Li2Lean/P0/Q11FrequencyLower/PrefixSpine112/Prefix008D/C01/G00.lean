/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7899 5120 37919 24576 60392728739 10000000000 11831723114445843009668366760)
    (Row.mk 37919 24576 94807 61440 60392728739 10000000000 29581101297364632574024877100)
    (Row.mk 94807 61440 63211 40960 60392728739 10000000000 19721929869127824676814478089)
    (Row.mk 63211 40960 47413 30720 60389690221 10000000000 14792344152548408085649286387)
    (Row.mk 47413 30720 189671 122880 60389690221 10000000000 59172963603161530292483008533)
    (Row.mk 189671 122880 6323 4096 60389690221 10000000000 1972551686209631921636901729) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C01
end

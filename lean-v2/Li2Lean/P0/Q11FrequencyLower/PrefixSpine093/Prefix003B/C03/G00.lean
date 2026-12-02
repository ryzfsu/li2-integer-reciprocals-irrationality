/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4593 5120 110251 122880 24535310993 5000000000 44064058835167756459368349203)
    (Row.mk 110251 122880 11027 12288 24535310993 5000000000 4406771043385911069429733070)
    (Row.mk 11027 12288 36763 40960 24535310993 5000000000 14690454002908644445054440386)
    (Row.mk 36763 40960 27577 30720 49089265769 10000000000 11018753389943536476104476445)
    (Row.mk 27577 30720 110327 122880 49089265769 10000000000 44078665087009667923698294746)
    (Row.mk 110327 122880 18391 20480 49089265769 10000000000 7347052765073069485781331539) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C03
end

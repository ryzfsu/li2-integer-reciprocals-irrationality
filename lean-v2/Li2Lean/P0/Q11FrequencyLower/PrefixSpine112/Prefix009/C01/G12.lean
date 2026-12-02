/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16121 10240 193471 122880 60279810007 10000000000 59890166760392148251117013045)
    (Row.mk 193471 122880 19349 12288 60279810007 10000000000 5989375181081492132851471979)
    (Row.mk 19349 12288 64503 40960 60279810007 10000000000 19965778950582746439365105684)
    (Row.mk 64503 40960 24191 15360 235466049 39062500 7487615235399225754702828819)
    (Row.mk 24191 15360 193547 122880 235466049 39062500 59904506905153324892486744438)
    (Row.mk 193547 122880 32261 20480 235466049 39062500 9984681986271416479305014249) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C01
end

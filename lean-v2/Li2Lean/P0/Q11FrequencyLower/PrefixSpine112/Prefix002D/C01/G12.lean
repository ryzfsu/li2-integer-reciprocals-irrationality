/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8521 10240 102271 122880 5792451551 1250000000 42528204684842094734847361281)
    (Row.mk 102271 122880 10229 12288 5792451551 1250000000 4253186683942594231655172601)
    (Row.mk 10229 12288 34103 40960 5792451551 1250000000 14178509655836665342685987850)
    (Row.mk 34103 40960 12791 15360 2317999217 500000000 5317398883637637479834250445)
    (Row.mk 12791 15360 102347 122880 2317999217 500000000 42542853144206095311681196240)
    (Row.mk 102347 122880 17061 20480 2317999217 500000000 7091085865471970267568729383) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C01
end

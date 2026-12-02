/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26447 20480 158701 122880 6051506831 1000000000 53311665235740918896681307724)
    (Row.mk 158701 122880 31 24 6051506831 1000000000 10413138866535733560507037)
    (Row.mk 31 24 52913 40960 6051506831 1000000000 17772958914710542145495541051)
    (Row.mk 52913 40960 79379 61440 2420910989 400000000 26661241239074829964054734899)
    (Row.mk 79379 61440 158777 122880 2420910989 400000000 53326088198719784767680417865)
    (Row.mk 158777 122880 13233 10240 2420910989 400000000 4444141158820394055844554013) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C05
end

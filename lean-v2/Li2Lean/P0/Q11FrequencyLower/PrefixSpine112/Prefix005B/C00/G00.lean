/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 719 640 138067 122880 567541399 100000000 49387236741085585755138400375)
    (Row.mk 138067 122880 69043 61440 567541399 100000000 24695429450061062552207693622)
    (Row.mk 69043 61440 9207 8192 567541399 100000000 3292965402815792163856513367)
    (Row.mk 9207 8192 34531 30720 7095868293 1250000000 12349525791858395052838761596)
    (Row.mk 34531 30720 138143 122880 7095868293 1250000000 49401725275715939651771889805)
    (Row.mk 138143 122880 23027 20480 7095868293 1250000000 8234224561181280159544459285) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C00
end

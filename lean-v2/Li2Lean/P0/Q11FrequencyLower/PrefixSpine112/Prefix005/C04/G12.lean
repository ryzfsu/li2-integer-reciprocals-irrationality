/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11371 10240 136471 122880 56390522917 10000000000 49082914587819310188934315346)
    (Row.mk 136471 122880 13649 12288 56390522917 10000000000 4908653818168893534635668875)
    (Row.mk 13649 12288 45503 40960 56390522917 10000000000 16363387252773364823828743600)
    (Row.mk 45503 40960 8533 7680 56403676111 10000000000 3068361582357287790018057223)
    (Row.mk 8533 7680 136547 122880 56403676111 10000000000 49097408859882281783724530468)
    (Row.mk 136547 122880 22761 20480 56403676111 10000000000 8183505397470156781363760790) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C04
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6811 10240 81751 122880 9529859891 2500000000 38556015906446814629671273705)
    (Row.mk 81751 122880 8177 12288 9529859891 2500000000 3855971125217578388270634372)
    (Row.mk 8177 12288 27263 40960 9529859891 2500000000 12854468854114296459949897955)
    (Row.mk 27263 40960 5113 7680 9536242277 2500000000 2410443864809897075635620255)
    (Row.mk 5113 7680 81827 122880 9536242277 2500000000 38570797076032393447102011155)
    (Row.mk 81827 122880 13641 20480 9536242277 2500000000 6429082046595870691744145466) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C04
end

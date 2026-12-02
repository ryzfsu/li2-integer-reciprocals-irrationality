/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2371 4096 71149 122880 33040769519 10000000000 36488151754188280496677519872)
    (Row.mk 71149 122880 139 240 33040769519 10000000000 71273180983281931055070400)
    (Row.mk 139 240 23729 40960 33040769519 10000000000 12165195176912027951221362026)
    (Row.mk 23729 40960 35603 61440 16535044043 5000000000 18249651178044151845783322827)
    (Row.mk 35603 61440 14245 24576 16535044043 5000000000 7300603827901964116648843077)
    (Row.mk 14245 24576 5937 10240 16535044043 5000000000 3042227990084453461314261539) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C05
end

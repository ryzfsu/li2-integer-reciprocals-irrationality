/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 30551 20480 36665 24576 15356124491 2500000000 11594869873640582126824259575)
    (Row.mk 36665 24576 11459 7680 15356124491 2500000000 3623621233771933403881769448)
    (Row.mk 11459 7680 61121 40960 15356124491 2500000000 19327176700679124373622357300)
    (Row.mk 61121 40960 91691 61440 3070642927 500000000 28992560226632084956398547902)
    (Row.mk 91691 61440 183401 122880 3070642927 500000000 57988710794033267653361644829)
    (Row.mk 183401 122880 3057 2048 3070642927 500000000 966538352072443477854032733) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C03
end

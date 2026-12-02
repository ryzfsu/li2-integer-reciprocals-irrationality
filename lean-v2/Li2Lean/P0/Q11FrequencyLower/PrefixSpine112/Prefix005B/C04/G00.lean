/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1457 1280 139891 122880 28578871177 5000000000 49734887373464506225544404715)
    (Row.mk 139891 122880 13991 12288 28578871177 5000000000 4973850792482701447466258549)
    (Row.mk 13991 12288 46643 40960 28578871177 5000000000 16580709486540030860921128772)
    (Row.mk 46643 40960 34987 30720 57170147601 10000000000 12436437244461839589594190754)
    (Row.mk 34987 30720 139967 122880 57170147601 10000000000 49749369479512428540335391839)
    (Row.mk 139967 122880 23331 20480 57170147601 10000000000 8292164994103153133029319848) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C04
end

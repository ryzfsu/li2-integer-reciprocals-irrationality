/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11637 10240 139663 122880 28553997579 5000000000 49691439463380512040151829650)
    (Row.mk 139663 122880 69841 61440 28553997579 5000000000 24847530106929380482565932764)
    (Row.mk 69841 61440 46567 40960 28553997579 5000000000 16566226982574694154680648788)
    (Row.mk 46567 40960 3493 3072 57120450871 10000000000 1242557541624502680328591391)
    (Row.mk 3493 3072 139739 122880 57120450871 10000000000 49705922365630464814171980176)
    (Row.mk 139739 122880 23293 20480 57120450871 10000000000 8284923841613130632456460820) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C03
end

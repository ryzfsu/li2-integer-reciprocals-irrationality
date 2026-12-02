/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6683 5120 160411 122880 60738846823 10000000000 53636130156719056487735944113)
    (Row.mk 160411 122880 16043 12288 60738846823 10000000000 5363973471768135969993847867)
    (Row.mk 16043 12288 53483 40960 60738846823 10000000000 17881113088477652918393369599)
    (Row.mk 53483 40960 40117 30720 30373018951 5000000000 13411735949994129135547028919)
    (Row.mk 40117 30720 160487 122880 30373018951 5000000000 53650548321314695224304369855)
    (Row.mk 160487 122880 26751 20480 30373018951 5000000000 8942358804908359373289257376) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C01
end

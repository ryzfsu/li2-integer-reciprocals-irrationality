/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1989 1280 190963 122880 60332756659 10000000000 59416856132607014105189632412)
    (Row.mk 190963 122880 95491 61440 60332756659 10000000000 29710221225378670846257132267)
    (Row.mk 95491 61440 63667 40960 60332756659 10000000000 19808009586396546789691001997)
    (Row.mk 63667 40960 9551 6144 15082699397 2500000000 2971380752895283475566357781)
    (Row.mk 9551 6144 191039 122880 15082699397 2500000000 59431201346907188066302808677)
    (Row.mk 191039 122880 31843 20480 15082699397 2500000000 9905797937699325758620548796) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C04
end

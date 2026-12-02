/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11143 10240 26747 24576 55744759859 10000000000 9712187028000950124655619624)
    (Row.mk 26747 24576 66877 61440 55744759859 10000000000 24282280628326882158186855451)
    (Row.mk 66877 61440 44591 40960 55744759859 10000000000 16189395785167491291240054310)
    (Row.mk 44591 40960 4181 3840 55758499733 10000000000 1517869169892339559611836212)
    (Row.mk 4181 3840 133811 122880 55758499733 10000000000 48575439499814925820270429827)
    (Row.mk 133811 122880 4461 4096 55758499733 10000000000 1619302184842887926821396655) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C06
end

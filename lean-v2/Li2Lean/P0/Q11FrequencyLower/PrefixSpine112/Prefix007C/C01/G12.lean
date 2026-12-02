/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14297 10240 171583 122880 61765242959 10000000000 55753418454467576408055156887)
    (Row.mk 171583 122880 85801 61440 61765242959 10000000000 27878507841907453894663262769)
    (Row.mk 85801 61440 57207 40960 61765242959 10000000000 18586870967133358045270527378)
    (Row.mk 57207 40960 4291 3072 6176816937 1000000000 1394105252680633792400750432)
    (Row.mk 4291 3072 171659 122880 6176816937 1000000000 55767807301293016123759181257)
    (Row.mk 171659 122880 28613 20480 6176816937 1000000000 9295234080600890413038447249) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C01
end

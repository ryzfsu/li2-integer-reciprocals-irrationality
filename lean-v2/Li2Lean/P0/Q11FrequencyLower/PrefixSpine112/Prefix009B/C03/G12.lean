/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16501 10240 198031 122880 12062803523 2000000000 60750310526146806628038515164)
    (Row.mk 198031 122880 19805 12288 12062803523 2000000000 6075389334704429147051620000)
    (Row.mk 19805 12288 66023 40960 12062803523 2000000000 20252492052949897104632241730)
    (Row.mk 66023 40960 24761 15360 30157628569 5000000000 7595132370195576814837561168)
    (Row.mk 24761 15360 198107 122880 30157628569 5000000000 60764641755190669062039174716)
    (Row.mk 198107 122880 33021 20480 30157628569 5000000000 10128037423288243756288529724) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C03
end

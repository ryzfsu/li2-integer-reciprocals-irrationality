/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8621 5120 206923 122880 6067269801 1000000000 62426103706430097823224169593)
    (Row.mk 206923 122880 103471 61440 6067269801 1000000000 31214841220851180378885099642)
    (Row.mk 103471 61440 68987 40960 6067269801 1000000000 20811087056198410917080526245)
    (Row.mk 68987 40960 10349 6144 30337928709 5000000000 3121841994355507733109842879)
    (Row.mk 10349 6144 206999 122880 30337928709 5000000000 62440418597248567015495619994)
    (Row.mk 206999 122880 34503 20480 30337928709 5000000000 10407332883168651667066006666) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C07
end

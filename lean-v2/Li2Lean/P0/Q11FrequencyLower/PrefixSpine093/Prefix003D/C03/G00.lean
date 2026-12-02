/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4897 5120 117547 122880 25679843699 5000000000 45464574490542915752863518946)
    (Row.mk 117547 122880 58783 61440 25679843699 5000000000 22734108679031280360014420387)
    (Row.mk 58783 61440 7839 8192 25679843699 5000000000 3031457346926138730368738633)
    (Row.mk 7839 8192 29401 30720 5137680377 1000000000 11368875757009172241391348192)
    (Row.mk 29401 30720 117623 122880 5137680377 1000000000 45479145830501595555241646902)
    (Row.mk 117623 122880 19607 20480 5137680377 1000000000 7580464768548668304881746217) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C03
end

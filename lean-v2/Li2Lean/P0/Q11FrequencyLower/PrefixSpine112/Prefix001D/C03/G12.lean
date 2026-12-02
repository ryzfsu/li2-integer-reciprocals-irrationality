/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7381 10240 88591 122880 41067599997 10000000000 39884118518731633568630957610)
    (Row.mk 88591 122880 8861 12288 41067599997 10000000000 3988780169310543265017746603)
    (Row.mk 8861 12288 29543 40960 41067599997 10000000000 13297161611784191820215122867)
    (Row.mk 29543 40960 11081 15360 10272808417 2500000000 4986895993185244980987416969)
    (Row.mk 11081 15360 88667 122880 10272808417 2500000000 39898851023502480296743854132)
    (Row.mk 88667 122880 14781 20480 10272808417 2500000000 6650422344903837988424484319) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C03
end

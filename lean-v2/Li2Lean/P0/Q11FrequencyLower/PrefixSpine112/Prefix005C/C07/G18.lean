/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4841 4096 145249 122880 1820867771 312500000 50755239468537140175244448511)
    (Row.mk 145249 122880 36317 30720 1820867771 312500000 12689713871701693848764814973)
    (Row.mk 36317 30720 48429 40960 1820867771 312500000 16920823829828752648680941161)
    (Row.mk 48429 40960 72653 61440 58278957531 10000000000 25383043738289459613680486464)
    (Row.mk 72653 61440 29065 24576 58278957531 10000000000 10153940689617617934945649936)
    (Row.mk 29065 24576 757 640 58278957531 10000000000 264444371895922389378964596) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C07
end

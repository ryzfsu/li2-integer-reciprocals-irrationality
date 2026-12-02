/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2639 2048 158359 122880 60468478137 10000000000 53246759235502825663343499201)
    (Row.mk 158359 122880 79189 61440 60468478137 10000000000 26625182619526503140214274892)
    (Row.mk 79189 61440 52799 40960 60468478137 10000000000 17751323743033522167846424933)
    (Row.mk 52799 40960 9901 7680 12095256983 2000000000 3328598575353015566170246852)
    (Row.mk 9901 7680 31687 24576 12095256983 2000000000 10652236633739759183798785751)
    (Row.mk 31687 24576 26409 20480 12095256983 2000000000 8877464853042491384097582322) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C04
end

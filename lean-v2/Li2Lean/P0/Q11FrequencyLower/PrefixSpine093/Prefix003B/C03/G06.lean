/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18391 20480 22073 24576 24553948731 5000000000 8817193614013261679995399116)
    (Row.mk 22073 24576 6899 7680 24553948731 5000000000 2755601220368703493995099238)
    (Row.mk 6899 7680 36801 40960 24553948731 5000000000 14697756985981056984501206295)
    (Row.mk 36801 40960 55211 61440 12281629271 2500000000 22048461183101981539594690468)
    (Row.mk 55211 61440 110441 122880 12281629271 2500000000 44100573750687539815788014721)
    (Row.mk 110441 122880 1841 2048 12281629271 2500000000 735070418523330111721824476) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C03
end

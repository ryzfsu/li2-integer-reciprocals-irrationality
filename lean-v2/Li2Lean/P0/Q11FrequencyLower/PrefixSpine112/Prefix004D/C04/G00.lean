/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1381 1280 26519 24576 3466713727 625000000 9668667083001878664015336456)
    (Row.mk 26519 24576 66307 61440 3466713727 625000000 24173481303509097448524487038)
    (Row.mk 66307 61440 44211 40960 3466713727 625000000 16116863260328421216714927866)
    (Row.mk 44211 40960 33163 30720 55481401489 10000000000 12088554234228664912368427973)
    (Row.mk 33163 30720 132671 122880 55481401489 10000000000 48357844074810441726830252448)
    (Row.mk 132671 122880 4423 4096 55481401489 10000000000 1612049039822555582539110064) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C04
end

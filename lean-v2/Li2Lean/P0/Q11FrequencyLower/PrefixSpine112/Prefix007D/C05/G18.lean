/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5905 4096 177169 122880 6189687051 1000000000 56810506638985805458414369205)
    (Row.mk 177169 122880 44297 30720 6189687051 1000000000 14203525126465551844702270236)
    (Row.mk 44297 30720 59069 40960 6189687051 1000000000 18939231453873615320002927370)
    (Row.mk 59069 40960 88613 61440 30948152707 5000000000 28410644103131915372177746420)
    (Row.mk 88613 61440 35449 24576 30948152707 5000000000 11364976407958654146800398237)
    (Row.mk 35449 24576 3693 2560 30948152707 5000000000 1183926580462734883147640548) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C05
end

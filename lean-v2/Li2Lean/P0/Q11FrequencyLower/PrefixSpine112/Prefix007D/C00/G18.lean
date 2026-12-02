/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5829 4096 174889 122880 61884499387 10000000000 56379161271090561779272244707)
    (Row.mk 174889 122880 43727 30720 61884499387 10000000000 14095689121893732764837593429)
    (Row.mk 43727 30720 58309 40960 61884499387 10000000000 18795450564228139288901109777)
    (Row.mk 58309 40960 87473 61440 61885574967 10000000000 28194973443210598928492423311)
    (Row.mk 87473 61440 34993 24576 61885574967 10000000000 11278708413757489224831765660)
    (Row.mk 34993 24576 7291 5120 61885574967 10000000000 2349880718324389050028448455) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C00
end

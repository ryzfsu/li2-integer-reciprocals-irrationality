/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 24281 20480 29141 24576 1823653331 312500000 10168403922171755625411149664)
    (Row.mk 29141 24576 36431 30720 1823653331 312500000 12711408813970567296687475363)
    (Row.mk 36431 30720 48581 40960 1823653331 312500000 16949750295131765319481196123)
    (Row.mk 48581 40960 72881 61440 58367988791 10000000000 25426433249700583407832127220)
    (Row.mk 72881 61440 145781 122880 58367988791 10000000000 50856482097903189176923918920)
    (Row.mk 145781 122880 1215 1024 58367988791 10000000000 423834147340872245883905962) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C00
end

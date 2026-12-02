/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 29449 20480 176713 122880 30949874071 5000000000 56724250493128849974833111128)
    (Row.mk 176713 122880 44183 30720 30949874071 5000000000 14181961156866460576848088209)
    (Row.mk 44183 30720 58917 40960 30949874071 5000000000 18910479583544759923913199850)
    (Row.mk 58917 40960 17677 12288 15474886313 2500000000 5673503286263628492741792902)
    (Row.mk 17677 12288 176789 122880 15474886313 2500000000 56738626963473979789562074910)
    (Row.mk 176789 122880 7367 5120 15474886313 2500000000 2364259210547895242878125801) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C04
end

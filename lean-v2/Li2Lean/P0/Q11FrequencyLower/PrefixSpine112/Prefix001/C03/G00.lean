/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 645 1024 77419 122880 903188339 250000000 37712527767894373281265300940)
    (Row.mk 77419 122880 38719 61440 903188339 250000000 18858115748431660512114586696)
    (Row.mk 38719 61440 25819 40960 903188339 250000000 12573311729276916632050847859)
    (Row.mk 25819 40960 19369 30720 36154432999 10000000000 9430909710201963204092642498)
    (Row.mk 19369 30720 15499 24576 36154432999 10000000000 7545468491161163638848523461)
    (Row.mk 15499 24576 12919 20480 36154432999 10000000000 6288507672139304988579728836) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C03
end

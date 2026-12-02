/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17821 20480 21389 24576 11992126457 2500000000 8685662512992815004815743994)
    (Row.mk 21389 24576 26741 30720 11992126457 2500000000 10857992100275224558374010409)
    (Row.mk 26741 30720 35661 40960 11992126457 2500000000 14478541404117198510826206095)
    (Row.mk 35661 40960 53501 61440 23993927909 5000000000 21719639999361225051917099027)
    (Row.mk 53501 61440 107021 122880 23993927909 5000000000 43442935760219742972661178468)
    (Row.mk 107021 122880 223 256 23993927909 5000000000 90513732285103652098525762) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C03
end

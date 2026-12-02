/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11903 10240 28571 24576 57785933401 10000000000 10059899056356551104347194473)
    (Row.mk 28571 24576 71437 61440 57785933401 10000000000 25151556645699493062848827729)
    (Row.mk 71437 61440 47631 40960 57785933401 10000000000 16768910428332492275090901137)
    (Row.mk 47631 40960 2233 1920 57797673611 10000000000 786099207227838801499381862)
    (Row.mk 2233 1920 142931 122880 57797673611 10000000000 50313967224155060204003484949)
    (Row.mk 142931 122880 4765 4096 57797673611 10000000000 1677252838990702040225386590) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C02
end

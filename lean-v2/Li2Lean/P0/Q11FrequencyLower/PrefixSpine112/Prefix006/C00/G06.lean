/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 24851 20480 29825 24576 29498920067 5000000000 10298517792793810193925632939)
    (Row.mk 29825 24576 18643 15360 29498920067 5000000000 6437025233688570370307797690)
    (Row.mk 18643 15360 49721 40960 29498920067 5000000000 17166604920039353418022662698)
    (Row.mk 49721 40960 74591 61440 14752025663 2500000000 25751713817900342400477429712)
    (Row.mk 74591 61440 149201 122880 14752025663 2500000000 51507040496559577665104257822)
    (Row.mk 149201 122880 2487 2048 14752025663 2500000000 858510889039964650238193971) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C00
end

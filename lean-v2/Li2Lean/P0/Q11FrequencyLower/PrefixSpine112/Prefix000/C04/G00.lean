/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 659 1280 63283 122880 5733730057 2000000000 34945587402225051568284357775)
    (Row.mk 63283 122880 31651 61440 5733730057 2000000000 17474661425099797037021848796)
    (Row.mk 31651 61440 21107 40960 5733730057 2000000000 11651019416804520874886718639)
    (Row.mk 21107 40960 3167 6144 114815441 40000000 1747839680144113398287642937)
    (Row.mk 3167 6144 63359 122880 114815441 40000000 34960528907621014103786065513)
    (Row.mk 63359 122880 10563 20480 114815441 40000000 5827377360774183051646325647) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C04
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 7045 4096 211369 122880 15235832337 2500000000 63263302327070145286000543140)
    (Row.mk 211369 122880 52847 30720 15235832337 2500000000 15816719785038090261204262068)
    (Row.mk 52847 30720 70469 40960 15235832337 2500000000 21090151981727817111881700746)
    (Row.mk 70469 40960 105713 61440 60947089523 10000000000 31637016371082390759913201805)
    (Row.mk 105713 61440 42289 24576 60947089523 10000000000 12655521906219543329383878780)
    (Row.mk 42289 24576 8811 5120 60947089523 10000000000 2636716096332650893949546140) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C00
end

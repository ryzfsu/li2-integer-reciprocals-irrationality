/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10383 10240 24923 24576 213567959 40000000 9363653505082845630525864046)
    (Row.mk 24923 24576 62317 61440 213567959 40000000 23410951334979299306163005305)
    (Row.mk 62317 61440 41551 40960 213567959 40000000 15608512598213417308682044426)
    (Row.mk 41551 40960 487 480 6675954863 1250000000 182926456638530522019304069)
    (Row.mk 487 480 124691 122880 6675954863 1250000000 46832807984433907826784796002)
    (Row.mk 124691 122880 4157 4096 6675954863 1250000000 1561214768318505237218429173) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C02
end

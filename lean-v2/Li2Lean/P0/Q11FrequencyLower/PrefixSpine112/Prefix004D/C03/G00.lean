/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1101 1024 132139 122880 55355130793 10000000000 48256277383700346360721259597)
    (Row.mk 132139 122880 66079 61440 55355130793 10000000000 24129952504965992400291873725)
    (Row.mk 66079 61440 44059 40960 55355130793 10000000000 16087844206008025329566223166)
    (Row.mk 44059 40960 33049 30720 27684604537 5000000000 12066790051995177464795376327)
    (Row.mk 33049 30720 26443 24576 27684604537 5000000000 9654157555961195019251242180)
    (Row.mk 26443 24576 22039 20480 27684604537 5000000000 8045735888917326522456698966) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C03
end

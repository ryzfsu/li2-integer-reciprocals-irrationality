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

theorem g18 : chainSix packedCoefficients
    (Row.mk 4765 4096 142969 122880 7226175107 1250000000 50321203099283138953085337161)
    (Row.mk 142969 122880 35747 30720 7226175107 1250000000 12581205253211186270922391117)
    (Row.mk 35747 30720 47669 40960 7226175107 1250000000 16776146303469776743842257772)
    (Row.mk 47669 40960 71513 61440 57821115117 10000000000 25166028395990172011080126229)
    (Row.mk 71513 61440 28609 24576 57821115117 10000000000 10067134931512247014827416059)
    (Row.mk 28609 24576 5961 5120 57821115117 10000000000 2097470521131477124973372976) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C02
end

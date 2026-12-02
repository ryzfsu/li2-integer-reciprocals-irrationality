/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1025 1024 123019 122880 10589804533 2000000000 46512843997132779736711756824)
    (Row.mk 123019 122880 61519 61440 10589804533 2000000000 23258240413404727246672216137)
    (Row.mk 61519 61440 41019 40960 10589804533 2000000000 15506705878743196220412881925)
    (Row.mk 41019 40960 30769 30720 26482501063 5000000000 11630938606349483165955150340)
    (Row.mk 30769 30720 24619 24576 26482501063 5000000000 9305478238863847082562036737)
    (Row.mk 24619 24576 20519 20480 26482501063 5000000000 7755171323833040718138731148) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C07
end

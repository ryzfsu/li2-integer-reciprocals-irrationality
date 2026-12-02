/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 299 256 143539 122880 57925958367 10000000000 50429733561405130905764496452)
    (Row.mk 143539 122880 71779 61440 57925958367 10000000000 25216675498276308190505142583)
    (Row.mk 71779 61440 47859 40960 57925958367 10000000000 16812322805268711032474325157)
    (Row.mk 47859 40960 35899 30720 28968771237 5000000000 12610146454792275157894949359)
    (Row.mk 35899 30720 28723 24576 28968771237 5000000000 10088840641328987512830777035)
    (Row.mk 28723 24576 23939 20480 28968771237 5000000000 8407970096372843580047017425) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C04
end

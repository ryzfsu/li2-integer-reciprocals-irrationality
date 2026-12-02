/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 16263 20480 97597 122880 22312724877 5000000000 41626491993591908368975083533)
    (Row.mk 97597 122880 6101 7680 22312724877 5000000000 2601885055079230807781420239)
    (Row.mk 6101 7680 6509 8192 22312724877 5000000000 2775588649378944450391586012)
    (Row.mk 6509 8192 48827 61440 5580860123 1250000000 20818749285924400006001405509)
    (Row.mk 48827 61440 97673 122880 5580860123 1250000000 41641167374769060151635204038)
    (Row.mk 97673 122880 8141 10240 5580860123 1250000000 3470403012454367662048576905) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C07
end

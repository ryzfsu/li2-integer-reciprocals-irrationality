/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30133 20480 180817 122880 7718388441 1250000000 57500327644431818376632469088)
    (Row.mk 180817 122880 45209 30720 7718388441 1250000000 14375979853690093865732547731)
    (Row.mk 45209 30720 12057 8192 7718388441 1250000000 3833834078291099724605712980)
    (Row.mk 12057 8192 90437 61440 771781 125000 28755551461626094275284814997)
    (Row.mk 90437 61440 180893 122880 771781 125000 57514694661419461955026250793)
    (Row.mk 180893 122880 3769 2560 771781 125000 1198297633101465083800744073) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C05
end

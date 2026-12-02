/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 19873 20480 119257 122880 405219047 78125000 45792346306410854075229228970)
    (Row.mk 119257 122880 29819 30720 405219047 78125000 11448996810624326386934022352)
    (Row.mk 29819 30720 7953 8192 405219047 78125000 3053308543823735136242371714)
    (Row.mk 7953 8192 59657 61440 51884800017 10000000000 22901634525496040378886258864)
    (Row.mk 59657 61440 119333 122880 51884800017 10000000000 45806909923410527246045309413)
    (Row.mk 119333 122880 4973 5120 51884800017 10000000000 1908772948942351059420026851) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C06
end

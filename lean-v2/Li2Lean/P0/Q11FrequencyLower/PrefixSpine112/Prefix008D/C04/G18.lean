/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 31881 20480 38261 24576 15080397133 2500000000 11896281674777765116868275216)
    (Row.mk 38261 24576 47831 30720 15080397133 2500000000 14871248629345866840540687695)
    (Row.mk 47831 30720 63781 40960 15080397133 2500000000 19829526883730561136617290936)
    (Row.mk 63781 40960 95681 61440 60319861487 10000000000 29746083387657612697129369515)
    (Row.mk 95681 61440 191381 122880 60319861487 10000000000 59495752889755844555174431666)
    (Row.mk 191381 122880 1595 1024 60319861487 10000000000 495827824954294097545522218) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C04
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8507 5120 204187 122880 7566509779 1250000000 61910677608026190657766681639)
    (Row.mk 204187 122880 102103 61440 7566509779 1250000000 30957128782572349535531952525)
    (Row.mk 102103 61440 13615 8192 7566509779 1250000000 4127855834244853258305546857)
    (Row.mk 13615 8192 51061 30720 12106954701 2000000000 15480354363402995003959549641)
    (Row.mk 51061 30720 204263 122880 12106954701 2000000000 61924997384963732094227448690)
    (Row.mk 204263 122880 34047 20480 12106954701 2000000000 10321429551288257393522854488) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C01
end

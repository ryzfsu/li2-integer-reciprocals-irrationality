/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 7273 4096 218209 122880 30718353393 5000000000 64550445091411835525874094443)
    (Row.mk 218209 122880 54557 30720 30718353393 5000000000 16138504772993652469705943514)
    (Row.mk 54557 30720 72749 40960 30718353393 5000000000 21519197694986104435082028035)
    (Row.mk 72749 40960 109133 61440 30720565941 5000000000 32280583535182102248682352499)
    (Row.mk 109133 61440 43657 24576 30720565941 5000000000 12912948209638708373206978907)
    (Row.mk 43657 24576 1137 640 30720565941 5000000000 336293307387747830941785605) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C07
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6589 4096 197689 122880 60306945263 10000000000 60685818193409715879380967218)
    (Row.mk 197689 122880 49427 30720 60306945263 10000000000 15172350294560049533124751035)
    (Row.mk 49427 30720 65909 40960 60306945263 10000000000 20230994717983193067472698625)
    (Row.mk 65909 40960 98873 61440 1507702003 250000000 30348283560269737185401195967)
    (Row.mk 98873 61440 39553 24576 1507702003 250000000 12140030015602299706764468258)
    (Row.mk 39553 24576 8241 5120 1507702003 250000000 2529322209431969425094620199) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C02
end

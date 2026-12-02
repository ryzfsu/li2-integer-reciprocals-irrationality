/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 35301 20480 42365 24576 60973596941 10000000000 12669828724338575298850310419)
    (Row.mk 42365 24576 52961 30720 60973596941 10000000000 15838180060481072663938609722)
    (Row.mk 52961 30720 70621 40960 60973596941 10000000000 21118765618045754050271329839)
    (Row.mk 70621 40960 105941 61440 30488705027 5000000000 31679936729166574441354470553)
    (Row.mk 105941 61440 211901 122880 30488705027 5000000000 63363450054513308445082539663)
    (Row.mk 211901 122880 883 512 30488705027 5000000000 264029277677829575508465170) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C01
end

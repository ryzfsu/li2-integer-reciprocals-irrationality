/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 223 256 107059 122880 1920287741 400000000 43450247208618756920238231371)
    (Row.mk 107059 122880 53539 61440 1920287741 400000000 21726951447766514634564830848)
    (Row.mk 53539 61440 35699 40960 1920287741 400000000 14485852852532947485886736172)
    (Row.mk 35699 40960 26779 30720 48026518947 10000000000 10865303548705616684131958322)
    (Row.mk 26779 30720 21427 24576 48026518947 10000000000 8692973961442034040875229988)
    (Row.mk 21427 24576 17859 20480 48026518947 10000000000 7244754232461369801455860830) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C04
end

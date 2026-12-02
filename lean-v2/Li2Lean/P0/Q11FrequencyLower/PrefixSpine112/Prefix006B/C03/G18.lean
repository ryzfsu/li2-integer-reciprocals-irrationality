/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5145 4096 154369 122880 5988187033 1000000000 52489194981614483254245197881)
    (Row.mk 154369 122880 38597 30720 5988187033 1000000000 13123200970670310971178131638)
    (Row.mk 38597 30720 51469 40960 5988187033 1000000000 17498804256550769579799936400)
    (Row.mk 51469 40960 77213 61440 14972697907 2500000000 26250010821265292330635318018)
    (Row.mk 77213 61440 30889 24576 14972697907 2500000000 10500726100263795536544705310)
    (Row.mk 30889 24576 1609 1280 14972697907 2500000000 546950409854379094019565447) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C03
end

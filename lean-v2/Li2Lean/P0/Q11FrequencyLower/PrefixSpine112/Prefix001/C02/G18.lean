/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 12881 20480 15461 24576 7214735377 2000000000 7538060919084283641010145113)
    (Row.mk 15461 24576 19331 30720 7214735377 2000000000 9423502138158695833100576794)
    (Row.mk 19331 30720 25781 40960 7214735377 2000000000 12565904157259792410920867294)
    (Row.mk 25781 40960 38681 61440 18050307437 5000000000 18850708176433209967126249506)
    (Row.mk 38681 61440 77381 122880 18050307437 5000000000 37705120195907126941029440102)
    (Row.mk 77381 122880 645 1024 18050307437 5000000000 314240200007605910296853209) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C02
end

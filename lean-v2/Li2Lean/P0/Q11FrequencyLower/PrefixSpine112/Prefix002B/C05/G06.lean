/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 16111 20480 19337 24576 5535093671 1250000000 8290070401022883740664376097)
    (Row.mk 19337 24576 1511 1920 5535093671 1250000000 647719097782422672787298428)
    (Row.mk 1511 1920 32241 40960 5535093671 1250000000 13819230827471539169751892031)
    (Row.mk 32241 40960 48371 61440 44302392743 10000000000 20730681339070359399897600023)
    (Row.mk 48371 61440 96761 122880 44302392743 10000000000 41465032845260952923568027746)
    (Row.mk 96761 122880 1613 2048 44302392743 10000000000 691145049729715252085013057) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C05
end

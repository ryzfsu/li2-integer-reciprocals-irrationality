/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 16301 20480 19565 24576 22355547791 5000000000 8334103356445783469290136903)
    (Row.mk 19565 24576 24461 30720 22355547791 5000000000 10418546332821352953587479384)
    (Row.mk 24461 30720 32621 40960 22355547791 5000000000 13892617950724020021801590974)
    (Row.mk 32621 40960 48941 61440 22366237047 5000000000 20840761172448150023950354522)
    (Row.mk 48941 61440 97901 122880 22366237047 5000000000 41685190809465567034736140980)
    (Row.mk 97901 122880 51 64 22366237047 5000000000 21712947523899632096171766) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C07
end

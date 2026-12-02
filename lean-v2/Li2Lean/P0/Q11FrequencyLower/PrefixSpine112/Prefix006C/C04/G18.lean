/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 26409 20480 158473 122880 30242037513 5000000000 53268395054319446683221591934)
    (Row.mk 158473 122880 39623 30720 30242037513 5000000000 13318000244223757692593365390)
    (Row.mk 39623 30720 52837 40960 30242037513 5000000000 17758535628661479843174050074)
    (Row.mk 52837 40960 15853 12288 1512296211 250000000 5327921278159041117241992002)
    (Row.mk 15853 12288 158549 122880 1512296211 250000000 53282818663715683159351543461)
    (Row.mk 158549 122880 6607 5120 1512296211 250000000 2220267688848458008308145364) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C04
end

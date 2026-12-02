/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6361 4096 190849 122880 30168397503 5000000000 59395338019527862231092992479)
    (Row.mk 190849 122880 47717 30720 30168397503 5000000000 14849731099005833563442766129)
    (Row.mk 47717 30720 63629 40960 30168397503 5000000000 19800836920930070693784506360)
    (Row.mk 63629 40960 95453 61440 60334755673 10000000000 29703048559915128834848403707)
    (Row.mk 95453 61440 38185 24576 60334755673 10000000000 11881936693429046508885304063)
    (Row.mk 38185 24576 1989 1280 60334755673 10000000000 618888227132676018761147101) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C03
end

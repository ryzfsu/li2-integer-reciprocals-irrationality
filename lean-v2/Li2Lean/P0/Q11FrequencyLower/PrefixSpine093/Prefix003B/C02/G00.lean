/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2287 2560 21959 24576 48921036559 10000000000 8795282660756923826858920884)
    (Row.mk 21959 24576 54907 61440 48921036559 10000000000 21990032738023202814409205514)
    (Row.mk 54907 61440 36611 40960 48921036559 10000000000 14661239208113647166812989814)
    (Row.mk 36611 40960 27463 30720 12234944271 2500000000 10996842437168549137633122269)
    (Row.mk 27463 30720 109871 122880 12234944271 2500000000 43991021849052138558868524069)
    (Row.mk 109871 122880 3663 4096 12234944271 2500000000 1466489130849357776149385635) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C02
end

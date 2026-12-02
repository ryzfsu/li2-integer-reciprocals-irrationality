/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2449 2048 146959 122880 29298805663 5000000000 51080619063169273948979161312)
    (Row.mk 146959 122880 73489 61440 29298805663 5000000000 25542116845777566124421062868)
    (Row.mk 73489 61440 48999 40960 29298805663 5000000000 17029282768215615429663108227)
    (Row.mk 48999 40960 18377 15360 29304198581 5000000000 6386432862805957769329134204)
    (Row.mk 18377 15360 29407 24576 29304198581 5000000000 10219015496992164999741979090)
    (Row.mk 29407 24576 24509 20480 29304198581 5000000000 8516448675364929840369994147) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C03
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1451 2560 69667 122880 16134559807 5000000000 36198102502954303253685003076)
    (Row.mk 69667 122880 34843 61440 16134559807 5000000000 18100911362368715358050325118)
    (Row.mk 34843 61440 4647 8192 16134559807 5000000000 2413702860236511476496983878)
    (Row.mk 4647 8192 17431 30720 4037393023 1250000000 9052315759849568197495412231)
    (Row.mk 17431 30720 69743 122880 4037393023 1250000000 36212983132302472290294548866)
    (Row.mk 69743 122880 11627 20480 4037393023 1250000000 6036117197045584117069414686) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C02
end

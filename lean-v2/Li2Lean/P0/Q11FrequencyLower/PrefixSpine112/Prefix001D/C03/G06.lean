/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 14743 20480 88477 122880 41020288191 10000000000 39862018797330353751085466068)
    (Row.mk 88477 122880 5531 7680 41020288191 10000000000 2491606385290695862528605224)
    (Row.mk 5531 7680 5901 8192 41020288191 10000000000 2657959033319453318416820177)
    (Row.mk 5901 8192 44267 61440 20521975753 5000000000 19936534401380634869423089957)
    (Row.mk 44267 61440 88553 122880 20521975753 5000000000 39876752073568458375793724696)
    (Row.mk 88553 122880 7381 10240 20521975753 5000000000 3323369609351856416954695801) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C03
end

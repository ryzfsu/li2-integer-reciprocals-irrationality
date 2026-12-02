/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16083 10240 38603 24576 60284842129 10000000000 11960824539794378457906294516)
    (Row.mk 38603 24576 96517 61440 60284842129 10000000000 29903853988826903596397998542)
    (Row.mk 96517 61440 64351 40960 60284842129 10000000000 19937097748935083780382675665)
    (Row.mk 64351 40960 12067 7680 15071027991 2500000000 3738429906651746155454269373)
    (Row.mk 12067 7680 193091 122880 15071027991 2500000000 59818463756523581968423758399)
    (Row.mk 193091 122880 6437 4096 15071027991 2500000000 1994068299903129823553155373) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C00
end

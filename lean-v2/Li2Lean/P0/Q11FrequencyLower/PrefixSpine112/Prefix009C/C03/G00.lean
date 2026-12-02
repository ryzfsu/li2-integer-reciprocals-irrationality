/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8393 5120 201451 122880 6041602367 1000000000 61395073335525316008938711671)
    (Row.mk 201451 122880 20147 12288 6041602367 1000000000 6139865454539652438368973557)
    (Row.mk 20147 12288 67163 40960 6041602367 1000000000 20467411915486361506605548630)
    (Row.mk 67163 40960 50377 30720 60418157047 10000000000 15351454234678634396090534121)
    (Row.mk 50377 30720 201527 122880 60418157047 10000000000 61409398122164424381076227014)
    (Row.mk 201527 122880 33591 20480 60418157047 10000000000 10235496549468380891754066052) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C03
end

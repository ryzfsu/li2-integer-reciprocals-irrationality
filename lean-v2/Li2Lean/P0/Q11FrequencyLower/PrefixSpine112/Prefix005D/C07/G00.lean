/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6189 5120 29711 24576 29447224143 5000000000 10276838967941211332087170997)
    (Row.mk 29711 24576 74287 61440 29447224143 5000000000 25693904097305734788933305851)
    (Row.mk 74287 61440 49531 40960 29447224143 5000000000 17130473844830730512012198209)
    (Row.mk 49531 40960 37153 30720 58904850031 10000000000 12848758714837847869531025122)
    (Row.mk 37153 30720 148631 122880 58904850031 10000000000 51398648169192237443028424604)
    (Row.mk 148631 122880 4955 4096 58904850031 10000000000 1713408715467263218856564991) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C07
end

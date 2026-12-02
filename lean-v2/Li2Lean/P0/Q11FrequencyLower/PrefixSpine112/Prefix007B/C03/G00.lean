/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1405 1024 168619 122880 15394101161 2500000000 55192105153320271633139882768)
    (Row.mk 168619 122880 84319 61440 15394101161 2500000000 27597852122914488115091532925)
    (Row.mk 84319 61440 56219 40960 15394101161 2500000000 18399767775404336319007569592)
    (Row.mk 56219 40960 42169 30720 1539516943 250000000 13800725598618685325348940872)
    (Row.mk 42169 30720 33739 24576 1539516943 250000000 11041300290123308824927327456)
    (Row.mk 33739 24576 28119 20480 1539516943 250000000 9201683415773464610314428230) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C03
end

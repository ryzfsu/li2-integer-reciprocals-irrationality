/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 10753 20480 64537 122880 29424707573 10000000000 35192025217910199119868974615)
    (Row.mk 64537 122880 16139 30720 29424707573 10000000000 8798939386555686957545967167)
    (Row.mk 16139 30720 4305 8192 29424707573 10000000000 2346632655184729914092067331)
    (Row.mk 4305 8192 32297 61440 14729139947 5000000000 17601611031284837887590319693)
    (Row.mk 32297 61440 64613 122880 14729139947 5000000000 35206954250633796539950980985)
    (Row.mk 64613 122880 2693 5120 14729139947 5000000000 1467111932999090501431124750) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C06
end

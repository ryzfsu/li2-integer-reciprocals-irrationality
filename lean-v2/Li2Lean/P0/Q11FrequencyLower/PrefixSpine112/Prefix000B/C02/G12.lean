/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5519 10240 66247 122880 30408908461 10000000000 35527749205792051695245775292)
    (Row.mk 66247 122880 33133 61440 30408908461 10000000000 17765738692065031283518771482)
    (Row.mk 33133 61440 4419 8192 30408908461 10000000000 2369013701134453463765875577)
    (Row.mk 4419 8192 259 480 3805123421 1250000000 138823959392447553740694677)
    (Row.mk 259 480 66323 122880 3805123421 1250000000 35542661646493675688783246357)
    (Row.mk 66323 122880 11057 20480 3805123421 1250000000 5924398273852066549349748165) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C02
end

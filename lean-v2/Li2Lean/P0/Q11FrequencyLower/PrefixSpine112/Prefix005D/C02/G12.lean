/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12207 10240 146503 122880 58510836939 10000000000 50993863385209180413194870719)
    (Row.mk 146503 122880 73261 61440 58510836939 10000000000 25498739190815378199525907391)
    (Row.mk 73261 61440 48847 40960 58510836939 10000000000 17000364454226667170719461089)
    (Row.mk 48847 40960 229 192 58521731059 10000000000 79694856763062787991517865)
    (Row.mk 229 192 146579 122880 58521731059 10000000000 51008323278674572427880067071)
    (Row.mk 146579 122880 24433 20480 58521731059 10000000000 8501989702271072088924783985) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C02
end

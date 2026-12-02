/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3871 5120 92923 122880 10705604591 2500000000 40723067887506400689047525866)
    (Row.mk 92923 122880 46471 61440 10705604591 2500000000 20363371980439163707258875834)
    (Row.mk 46471 61440 30987 40960 10705604591 2500000000 13576806668022780408875942633)
    (Row.mk 30987 40960 4649 6144 42844959761 10000000000 2036704800854230670688901704)
    (Row.mk 4649 6144 92999 122880 42844959761 10000000000 40737771999935312247932028935)
    (Row.mk 92999 122880 15503 20480 42844959761 10000000000 6790241325438100497673028417) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C05
end

/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 12197 20480 73201 122880 136322611 40000000 36889338118101628432633572451)
    (Row.mk 73201 122880 3661 6144 136322611 40000000 1844652528452524379451479721)
    (Row.mk 3661 6144 24413 40960 136322611 40000000 12298920993132302285064603872)
    (Row.mk 24413 40960 36629 61440 34109098349 10000000000 18450237674576570391018732153)
    (Row.mk 36629 61440 73277 122880 34109098349 10000000000 36904187678331438855534914521)
    (Row.mk 73277 122880 1527 2560 34109098349 10000000000 768914582644667614570950363) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C01
end

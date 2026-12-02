/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6949 5120 33359 24576 61427427151 10000000000 10969307091388943444152388476)
    (Row.mk 33359 24576 83407 61440 61427427151 10000000000 27425067862279818101605585116)
    (Row.mk 83407 61440 55611 40960 61427427151 10000000000 18284578659939757264726048891)
    (Row.mk 55611 40960 41713 30720 30716216007 5000000000 13714334055681514150994899012)
    (Row.mk 41713 30720 166871 122880 30716216007 5000000000 54860936453282422596027663280)
    (Row.mk 166871 122880 5563 4096 30716216007 5000000000 1828817889049693369568254673) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C07
end

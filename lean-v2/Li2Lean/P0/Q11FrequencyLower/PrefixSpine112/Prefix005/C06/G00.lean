/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2857 2560 27431 24576 452380377 80000000 9842670626815771050659145594)
    (Row.mk 27431 24576 68587 61440 452380377 80000000 24608488054880155681326691417)
    (Row.mk 68587 61440 45731 40960 452380377 80000000 16406866356113332640328003829)
    (Row.mk 45731 40960 34303 30720 56560552173 10000000000 12306055502455422764301255257)
    (Row.mk 34303 30720 137231 122880 56560552173 10000000000 49227844934209165770793158798)
    (Row.mk 137231 122880 4575 4096 56560552173 10000000000 1641048928050206531073773296) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C06
end
